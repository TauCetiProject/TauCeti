/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.Topology.Algebra.Module.FGContinuous.Compacts
-- Non-public: used only inside proofs.
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.RepresentationTheory.Character.OfGL
import TauCeti.RepresentationTheory.Semisimple.TraceForm
import TauCeti.RepresentationTheory.Trace.Coefficient
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Continuity of a semisimple representation from its character

Let `ρ` be a finite-dimensional representation of a monoid `G` with continuous right
translations over a topological field `k`, given only as an abstract homomorphism, with no
continuity assumed. If `ρ` is semisimple, `k` has characteristic zero and the character
`g ↦ tr(ρ g)` is continuous, then `ρ` is continuous: every linear functional of `ρ`, in particular
every matrix coefficient, is a continuous function on `G`.

The reason is that on the span `S` of the operators `ρ g` the trace pairing is nondegenerate
(`Representation.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero`). In finite dimension every
linear functional on `S` is then a linear combination of the functionals `x ↦ tr(x ρ(h))`, and along
`ρ` such a functional is the translate `g ↦ tr(ρ(g h))` of the character, which is continuous. The
argument works in any characteristic for representations whose trace pairing is nondegenerate on
`S` (`Representation.continuous_linearMap_apply_of_continuous_character_of_nondegenerate`); only
the passage from semisimplicity to nondegeneracy uses characteristic zero.

This is how a representation reconstructed from its trace, for instance by specializing a
continuous determinant or pseudocharacter, is shown to be continuous. Neither algebraic closedness
nor absolute irreducibility of `ρ` is needed.

The same argument applies to a field `k` without a topology that is an algebra over a topological
ring `R`, for example an algebraic closure of `ℚ_ℓ` over `ℤ_ℓ`. If the character is FG-continuous
over `R` on compact subsets of `G` (`TauCeti.FGContinuousOnCompacts`), then so is every linear
functional of `ρ`.

## Main results

* `Representation.continuous_linearMap_apply_of_continuous_character_of_nondegenerate`: if the trace
  pairing is nondegenerate on the span of `ρ`, every linear functional of `ρ` is as continuous as
  the character.
* `Representation.continuous_linearMap_apply_of_continuous_character`: the same for a semisimple
  `ρ` in characteristic zero.
* `Representation.continuous_action_of_continuous_character_of_nondegenerate`: nondegeneracy and
  continuous character imply joint continuity on the module topology in any characteristic.
* `Representation.continuous_action_of_continuous_character`: a semisimple representation in
  characteristic zero with continuous character acts jointly continuously on `V` with its module
  topology.
* `MonoidHom.continuous_of_continuous_trace_of_nondegenerate`: the matrix form under
  nondegeneracy in any characteristic.
* `MonoidHom.continuous_of_continuous_trace`: a homomorphism `G →* GL_n(k)` whose representation
  on `k ^ n` is semisimple, in characteristic zero, is continuous when its trace is.
* `Representation.fgContinuousOnCompacts_linearMap_apply_of_character_of_nondegenerate` and
  `Representation.fgContinuousOnCompacts_linearMap_apply_of_character`: the same for FG-continuity
  on compact subsets.
* `MonoidHom.forall_fgContinuousOnCompacts_apply_iff_trace`: the entries of a semisimple
  homomorphism `G →* GL_n(k)`, in characteristic zero, are FG-continuous on compact subsets exactly
  when its trace is.

## Provenance

`Representation.continuous_linearMap_apply_of_continuous_character_of_nondegenerate` and
`MonoidHom.continuous_of_continuous_trace` are adapted from `New.IsTraceNondeg.continuous_of_trace`
(file `src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean`), with its hypothesis
`New.IsTraceNondeg` (file `src/Lib/General/LinearAlgebra/MatrixPolynomials.lean`) stated inline, in
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The
basis-free statement for representations on a vector space, the derivation of nondegeneracy from
semisimplicity in characteristic zero, the joint continuity on the module topology and the results
on FG-continuity are new here.

## References

* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*, Duke
  Math. J. 63 (1991), 281–332.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.1.1 and Proposition VIII.3.8, for FG-continuity.
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [TopologicalSpace k] [Monoid G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V]

/-- **The character controls the linear functionals of a representation with nondegenerate trace
pairing.** Suppose that the only element `f` of the span of the operators `ρ g` with
`tr(f ρ(g)) = 0` for all `g` is `0`, and that the character of `ρ` is continuous. Then
`g ↦ φ (ρ g)` is continuous for every linear functional `φ` on `End_k(V)`. No assumption on the
characteristic of `k` is made. -/
theorem continuous_linearMap_apply_of_continuous_character_of_nondegenerate
    [ContinuousAdd k] [ContinuousConstSMul k k] [ContinuousConstSMul Gᵐᵒᵖ G]
    (ρ : Representation k G V)
    (hρ : ∀ f ∈ Submodule.span k (Set.range ρ), (∀ g, LinearMap.trace k V (f * ρ g) = 0) → f = 0)
    (hχ : Continuous ρ.character) (φ : Module.End k V →ₗ[k] k) :
    Continuous fun g ↦ φ (ρ g) := by
  obtain ⟨c, hc⟩ := ρ.exists_forall_apply_eq_sum_character_of_nondegenerate hρ φ
  simp only [hc, Finsupp.sum]
  refine continuous_finsetSum _ fun h _ ↦ ?_
  have hmul : Continuous (fun g : G ↦ g * h) := by
    simpa only [op_smul_eq_mul] using
      (continuous_const_smul (MulOpposite.op h) : Continuous (fun x : G ↦ MulOpposite.op h • x))
  refine ((hχ.comp hmul).const_smul (c h)).congr fun g ↦ ?_
  rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul]

/-- **The linear functionals of a semisimple representation are as continuous as its character.**
Over a topological field of characteristic zero, if `ρ` is a finite-dimensional semisimple
representation whose character is continuous, then `g ↦ φ (ρ g)` is continuous for every linear
functional `φ` on `End_k(V)`; for instance every matrix coefficient of `ρ` is continuous. -/
theorem continuous_linearMap_apply_of_continuous_character [CharZero k] [FiniteDimensional k V]
    [ContinuousAdd k] [ContinuousConstSMul k k] [ContinuousConstSMul Gᵐᵒᵖ G]
    (ρ : Representation k G V)
    [ρ.IsSemisimpleRepresentation] (hχ : Continuous ρ.character) (φ : Module.End k V →ₗ[k] k) :
    Continuous fun g ↦ φ (ρ g) :=
  ρ.continuous_linearMap_apply_of_continuous_character_of_nondegenerate
    (fun _ hf h ↦ ρ.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero hf h) hχ φ

/-- A representation with nondegenerate trace pairing and continuous character acts jointly
continuously on its vector space with the module topology, in any characteristic. -/
theorem continuous_action_of_continuous_character_of_nondegenerate
    [IsTopologicalSemiring k] [ContinuousConstSMul Gᵐᵒᵖ G] [TopologicalSpace V]
    [IsModuleTopology k V] (ρ : Representation k G V)
    (hρ : ∀ f ∈ Submodule.span k (Set.range ρ), (∀ g, LinearMap.trace k V (f * ρ g) = 0) → f = 0)
    (hχ : Continuous ρ.character) : Continuous fun p : G × V ↦ ρ p.1 p.2 := by
  have := finiteDimensional_of_nondegenerate ρ hρ
  let b := Module.finBasis k V
  refine (TauCeti.ModuleTopology.continuous_linearMap_apply_iff_continuous_toMatrix b b ρ).2
    (continuous_matrix fun i j ↦ ?_)
  exact ρ.continuous_linearMap_apply_of_continuous_character_of_nondegenerate hρ hχ
    (Matrix.entryLinearMap k k i j ∘ₗ (LinearMap.toMatrix b b).toLinearMap)

/-- **A semisimple representation with continuous character is continuous.** Over a topological
field of characteristic zero, a finite-dimensional semisimple representation whose character is
continuous acts jointly continuously on `V` with its module topology. -/
theorem continuous_action_of_continuous_character [CharZero k] [FiniteDimensional k V]
    [IsTopologicalSemiring k] [ContinuousConstSMul Gᵐᵒᵖ G] [TopologicalSpace V]
    [IsModuleTopology k V] (ρ : Representation k G V)
    [ρ.IsSemisimpleRepresentation] (hχ : Continuous ρ.character) :
    Continuous fun p : G × V ↦ ρ p.1 p.2 :=
  ρ.continuous_action_of_continuous_character_of_nondegenerate
    (fun _ hf h ↦ ρ.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero hf h) hχ

end Representation

/-! ### FG-continuity -/

section FGContinuous

open TauCeti

variable {G k : Type*} [Monoid G] [TopologicalSpace G] [ContinuousConstSMul Gᵐᵒᵖ G] [Field k]
  {R : Type*} [CommSemiring R] [TopologicalSpace R] [Algebra R k]

namespace Representation

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- **The character controls the FG-continuity of a representation with nondegenerate trace
pairing**: if the character is FG-continuous over `R` on compact subsets of `G`, then so is
`g ↦ φ (ρ g)` for every linear functional `φ` on `End_k(V)`. The field `k` has no topology, and its
characteristic is arbitrary. -/
theorem fgContinuousOnCompacts_linearMap_apply_of_character_of_nondegenerate
    (hρ : ∀ f ∈ Submodule.span k (Set.range ρ), (∀ g, LinearMap.trace k V (f * ρ g) = 0) → f = 0)
    (hχ : FGContinuousOnCompacts R ρ.character) (φ : Module.End k V →ₗ[k] k) :
    FGContinuousOnCompacts R fun g ↦ φ (ρ g) := by
  obtain ⟨c, hc⟩ := ρ.exists_forall_apply_eq_sum_character_of_nondegenerate hρ φ
  simp only [hc, Finsupp.sum]
  refine .sum fun h _ ↦ ?_
  simpa only [op_smul_eq_mul, LinearMap.mulLeft_apply] using
    (hχ.comp (continuous_const_smul (MulOpposite.op h))).map (LinearMap.mulLeft R (c h))

/-- **The linear functionals of a semisimple representation are as FG-continuous as its character**,
in characteristic zero: if the character is FG-continuous over `R` on compact subsets of `G`, then
so is `g ↦ φ (ρ g)` for every linear functional `φ` on `End_k(V)`. -/
theorem fgContinuousOnCompacts_linearMap_apply_of_character [CharZero k] [FiniteDimensional k V]
    [ρ.IsSemisimpleRepresentation] (hχ : FGContinuousOnCompacts R ρ.character)
    (φ : Module.End k V →ₗ[k] k) : FGContinuousOnCompacts R fun g ↦ φ (ρ g) :=
  ρ.fgContinuousOnCompacts_linearMap_apply_of_character_of_nondegenerate
    (fun _ hf h ↦ ρ.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero hf h) hχ φ

end Representation

/-- **FG-continuity of a semisimple matrix representation is a condition on its trace.** Let `k` be
a field of characteristic zero and `r : G →* GL_n(k)` a homomorphism whose representation on `k ^ n`
is semisimple. The entries of `r` are FG-continuous over `R` on compact subsets of `G` if and only
if its trace is. -/
theorem MonoidHom.forall_fgContinuousOnCompacts_apply_iff_trace {n : Type*} [Fintype n]
    [DecidableEq n] [CharZero k] (r : G →* Matrix.GeneralLinearGroup n k)
    [(Representation.ofGL r).IsSemisimpleRepresentation] :
    (∀ i j, FGContinuousOnCompacts R fun g ↦ (r g).val i j) ↔
      FGContinuousOnCompacts R fun g ↦ (r g).val.trace := by
  refine ⟨fun h ↦ ?_, fun h i j ↦ ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply]
    exact .sum fun i _ ↦ h i i
  have hχ : (Representation.ofGL r).character = fun g ↦ (r g).val.trace :=
    funext (Representation.character_ofGL_apply r)
  simpa using (Representation.ofGL r).fgContinuousOnCompacts_linearMap_apply_of_character
    (R := R) (hχ ▸ h) (Matrix.entryLinearMap k k i j ∘ₗ LinearMap.toMatrix'.toLinearMap)

end FGContinuous

namespace MonoidHom

variable {G k n : Type*} [Group G] [TopologicalSpace G] [ContinuousConstSMul Gᵐᵒᵖ G]
  [ContinuousInv G] [Field k] [TopologicalSpace k] [Fintype n] [DecidableEq n]

/-- A matrix representation with nondegenerate trace pairing on the span of its operators is
continuous whenever its trace is continuous, in any characteristic. -/
theorem continuous_of_continuous_trace_of_nondegenerate [ContinuousAdd k]
    [ContinuousConstSMul k k] (r : G →* GL n k)
    (hρ : ∀ f ∈ Submodule.span k (Set.range
      ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp r) :
        Representation k G (n → k))),
      (∀ g, LinearMap.trace k (n → k)
        (f * ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp r)) g) = 0) →
        f = 0)
    (htr : Continuous fun g ↦ (r g : Matrix n n k).trace) : Continuous r := by
  let ρ : Representation k G (n → k) :=
    (Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp r)
  have hρ_apply (g : G) : ρ g = Matrix.toLin' (r g : Matrix n n k) := by
    simp [ρ, Matrix.toLin'_apply']
  have hχ : Continuous ρ.character := htr.congr fun g ↦ by
    simp [Representation.character, hρ_apply, Matrix.trace_mulVecLin_eq]
  have hval : Continuous fun g ↦ (r g : Matrix n n k) := continuous_matrix fun i j ↦
    (ρ.continuous_linearMap_apply_of_continuous_character_of_nondegenerate hρ hχ
      (Matrix.entryLinearMap k k i j ∘ₗ LinearMap.toMatrix'.toLinearMap)).congr fun g ↦ by
        simp [hρ_apply]
  exact Continuous.of_coeHom_comp (f := r) hval

/-- **A semisimple matrix representation with continuous trace is continuous.** Let `k` be a
topological field of characteristic zero and `r : G →* GL_n(k)` a homomorphism from a group with
continuous right translations and continuous inversion whose representation on `k ^ n` is
semisimple. If `g ↦ tr(r g)` is continuous, then `r` is continuous for the topology of `GL_n(k)`
as the units of the matrix ring. -/
theorem continuous_of_continuous_trace [CharZero k] [ContinuousAdd k]
    [ContinuousConstSMul k k] (r : G →* GL n k)
    [Representation.IsSemisimpleRepresentation
      ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp r) :
        Representation k G (n → k))]
    (htr : Continuous fun g ↦ (r g : Matrix n n k).trace) : Continuous r := by
  apply r.continuous_of_continuous_trace_of_nondegenerate ?_ htr
  exact fun _ hf h ↦
    Representation.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero _ hf h

end MonoidHom
