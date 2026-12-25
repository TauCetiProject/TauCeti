/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.ForgetGrading
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Equation
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
import TauCeti.Algebra.CharP.NegOnePow
import TauCeti.LinearAlgebra.Multilinear.Comp.Split
import TauCeti.LinearAlgebra.Multilinear.Flip
import TauCeti.LinearAlgebra.Multilinear.Homogeneous

/-!
# Forgetting the grading of a morphism of `A∞` modules in characteristic two

Over a ring of characteristic two, a `ℤ`-graded right `A∞` module over a nonunital DG algebra
`(A, d)` is an ungraded `A∞` module with the same operations
(`TauCeti.AInfinityRightModule.toUngradedAInfinityRightModule`), the type `A` modules of bordered
Heegaard Floer homology. This file does the same for morphisms: a morphism `f : M → N` of graded
right `A∞` modules (`TauCeti.AInfinityRightModuleHom`) is a morphism of the ungraded modules
(`TauCeti.UngradedAInfinityRightModuleHom`) whose component `f_{n+1}(x, a₁, …, aₙ)` is the
unsuspended component `f.component n x a`
(`TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom`).

The relations of the ungraded morphism are the unsuspended module-morphism equations
`TauCeti.AInfinityRightModuleHom.componentEquation`. In characteristic two their signs are `1`, and
over a DG algebra the terms in which the algebra collapses a block of inputs are the differential
and product terms (`TauCeti.IsNonUnitalDGAlgebra.sum_range_sum_Icc_evalNat_replaceBlock_m`). The
graded equations hold on homogeneous inputs; the ungraded relations are multilinear, so they
hold on all inputs (`MultilinearMap.eq_zero_of_forall_evalNat_apply_eq_zero`).

Forgetting the grading is a functor: it sends the identity morphism to the identity morphism
(`TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_id`) and composites to
composites (`TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_comp`). So the
maps of box tensor products induced by morphisms of type `A` modules
(`TauCeti.LowDimTopology.Bordered.TypeA.Hom`) apply to the morphisms of the graded theory.

Homotopies forget in the same way. A homotopy `H` between `f` and `g`
(`TauCeti.AInfinityRightModuleHom.Homotopy`) is a homotopy between the ungraded morphisms
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy`) whose component `h_{n+1}(x, a₁, …, aₙ)` is
the unsuspended component `H.component n x a`
(`TauCeti.AInfinityRightModuleHom.Homotopy.toUngradedHomotopy`). Its relations are the unsuspended
homotopy equations `TauCeti.AInfinityRightModuleHom.Homotopy.componentEquation`, in which
`f - g = f + g` in characteristic two. Forgetting the grading sends the zero homotopy, reversal,
concatenation and the composites of homotopies with morphisms on either side to their ungraded
counterparts. So homotopic morphisms of the graded theory induce homotopic maps of box tensor
products (`TauCeti.LowDimTopology.Bordered.TypeA.Homotopy`).

## Main definitions

* `TauCeti.AInfinityRightModuleHom.ungradedMap`: the unsuspended components of a morphism as
  multilinear maps in the algebra inputs with values in linear maps.
* `TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom`: in characteristic two, a
  morphism of right `A∞` modules over a nonunital DG algebra as a morphism of the ungraded modules.
* `TauCeti.AInfinityRightModuleHom.Homotopy.ungradedMap`: the unsuspended components of a
  homotopy as multilinear maps in the algebra inputs with values in linear maps.
* `TauCeti.AInfinityRightModuleHom.Homotopy.toUngradedHomotopy`: in characteristic two, a homotopy
  of morphisms of right `A∞` modules over a nonunital DG algebra as a homotopy of the ungraded
  morphisms.

## Main results

* `TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_id` and
  `TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_comp`: forgetting the grading
  preserves identities and composition.
* `TauCeti.AInfinityRightModuleHom.Homotopy.toUngradedHomotopy_refl`,
  `TauCeti.AInfinityRightModuleHom.Homotopy.toUngradedHomotopy_symm` and
  `TauCeti.AInfinityRightModuleHom.Homotopy.toUngradedHomotopy_trans`: forgetting the grading
  preserves the zero homotopy, reversal and concatenation.
* `TauCeti.AInfinityRightModuleHom.Homotopy.toUngradedHomotopy_compRight_map` and
  `TauCeti.AInfinityRightModuleHom.Homotopy.toUngradedHomotopy_compLeft_map`: forgetting the
  grading preserves the composites of homotopies with morphisms.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Section 2.1 (morphisms of `A∞` modules over `𝔽₂` and their homotopies).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Section 4 (morphisms of `A∞` modules and their sign conventions).
-/

public section

open Finset
open _root_.MultilinearMap (evalNat evalNat_def)

namespace TauCeti

variable {R A M N P : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

namespace AInfinityRightModuleHom

/-! ### The components as multilinear maps in the algebra inputs -/

section UngradedMap

variable {AA : AInfinityAlgebra R A} {MM : AInfinityRightModule AA M}
  {NN : AInfinityRightModule AA N} (f : AInfinityRightModuleHom MM NN)

/-- The unsuspended component `f_{n+1}` of a morphism of right `A∞` modules, with its `n` algebra
inputs first: a multilinear map in the algebra inputs with values in the linear maps between the
modules. This is the form of the components of a morphism of ungraded `A∞` modules
(`TauCeti.UngradedAInfinityRightModuleHom`). -/
noncomputable def ungradedMap (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N) :=
  (f.component n).flipMultilinear

@[simp]
theorem ungradedMap_apply (n : ℕ) (a : Fin n → A) (x : M) :
    f.ungradedMap n a x = f.component n x a :=
  (f.component n).flipMultilinear_apply_apply a x

end UngradedMap

/-! ### The ungraded morphism -/

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A} {h : IsNonUnitalDGAlgebra 𝒜 d} {MM : AInfinityRightModule h.toAInfinityAlgebra M}
  {NN : AInfinityRightModule h.toAInfinityAlgebra N}
  {PP : AInfinityRightModule h.toAInfinityAlgebra P}

/-- On algebra inputs indexed by `ℕ`, the four terms of the relation of length `n` of an ungraded
family `F` whose components are the flipped components `φ` (`F k a x = φ k x a`) are the `evalNat`
sums of the unsuspended equations: the source composites, the target composites, the differential
terms and the product terms. This is shared by morphisms and homotopies, in both directions
between the graded and the ungraded theories. -/
theorem ungradedRelation_eq_sum_evalNat [CharP R 2]
    (F : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (M →ₗ[R] N))
    (φ : (k : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin k => A) N)
    (hF : ∀ k a x, F k a x = φ k x a) (n : ℕ) (x : M) (b : ℕ → A) :
    ∑ k : Fin (n + 1), F (n - k) (fun l => b (k + l))
        (MM.toUngradedAInfinityRightModule.act k (fun l => b l) x) +
      ∑ k : Fin (n + 1), NN.toUngradedAInfinityRightModule.act (n - k) (fun l => b (k + l))
        (F k (fun l => b l) x) +
      ungradedStasheffDiff F d n (fun i : Fin n => b i) x +
      ungradedStasheffMul F n (fun i : Fin n => b i) x =
    ∑ k ∈ range (n + 1), evalNat (φ (n - k) (evalNat (MM.m (k + 1) x) b)) (fun j => b (k + j)) +
      ∑ k ∈ range (n + 1), evalNat (NN.m (n - k + 1) (evalNat (φ k x) b)) (fun j => b (k + j)) +
      ungradedStasheffDiff (fun k => φ k x) d n (fun i : Fin n => b i) +
      ungradedStasheffMul (fun k => φ k x) n (fun i : Fin n => b i) := by
  -- The composite terms are those of the unsuspended equation.
  have hsrc : ∑ k : Fin (n + 1), F (n - k) (fun l => b (k + l))
      (MM.toUngradedAInfinityRightModule.act k (fun l => b l) x) = ∑ k ∈ range (n + 1),
        evalNat (φ (n - k) (evalNat (MM.m (k + 1) x) b)) fun j => b (k + j) := by
    simp only [hF, AInfinityRightModule.toUngradedAInfinityRightModule_act]
    exact MultilinearMap.sum_fin_apply_apply_eq_sum_range_evalNat (fun j => φ j)
      (fun k => MM.m (k + 1) x) n b
  have htgt : ∑ k : Fin (n + 1), NN.toUngradedAInfinityRightModule.act (n - k)
      (fun l => b (k + l)) (F k (fun l => b l) x) = ∑ k ∈ range (n + 1),
        evalNat (NN.m (n - k + 1) (evalNat (φ k x) b)) fun j => b (k + j) := by
    simp only [hF, AInfinityRightModule.toUngradedAInfinityRightModule_act]
    exact MultilinearMap.sum_fin_apply_apply_eq_sum_range_evalNat (fun j => NN.m (j + 1))
      (fun k => φ k x) n b
  rw [hsrc, htgt, ungradedStasheffDiff_apply_eq_of_apply_eq _ _ fun k a => hF k a x,
    ungradedStasheffMul_apply_eq_of_apply_eq _ _ fun k a => hF k a x]

/-- The relation of length `n` of an ungraded family `F` is multilinear in the algebra inputs, so
it agrees with a multilinear map `Ψ` on all inputs once it does on homogeneous inputs. This is
shared by morphisms (`Ψ = 0`) and homotopies (`Ψ = f_{n+1} + g_{n+1}`). -/
private theorem ungradedRelation_eq_of_mem [CharP R 2]
    (F : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (M →ₗ[R] N)) (n : ℕ)
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N))
    (hF : ∀ {x : M} {e : ℤ}, x ∈ MM.grading.piece e → ∀ (deg : ℕ → ℤ) (b : ℕ → A),
      (∀ i < n, b i ∈ 𝒜 (deg i)) →
      ∑ k : Fin (n + 1), F (n - k) (fun l => b (k + l))
          (MM.toUngradedAInfinityRightModule.act k (fun l => b l) x) +
        ∑ k : Fin (n + 1), NN.toUngradedAInfinityRightModule.act (n - k) (fun l => b (k + l))
          (F k (fun l => b l) x) +
        ungradedStasheffDiff F d n (fun i : Fin n => b i) x +
        ungradedStasheffMul F n (fun i : Fin n => b i) x = Ψ (fun i : Fin n => b i) x)
    (a : Fin n → A) (x : M) :
    ∑ k : Fin (n + 1), F (n - k) (fun l => a ⟨k + l, by omega⟩)
        (MM.toUngradedAInfinityRightModule.act k (fun l => a ⟨l, by omega⟩) x) +
      ∑ k : Fin (n + 1), NN.toUngradedAInfinityRightModule.act (n - k)
        (fun l => a ⟨k + l, by omega⟩) (F k (fun l => a ⟨l, by omega⟩) x) +
      ungradedStasheffDiff F d n a x + ungradedStasheffMul F n a x = Ψ a x := by
  -- The relation minus `Ψ`, as a multilinear map in the algebra inputs.
  set Φ : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N) :=
    ∑ k : Fin (n + 1), (F (n - k)).compSplit (MM.toUngradedAInfinityRightModule.act k) (by omega) +
      ∑ k : Fin (n + 1), (NN.toUngradedAInfinityRightModule.act (n - k)).compSplit (F k)
        (by omega) +
      ungradedStasheffDiffMultilinear F d n + ungradedStasheffMulMultilinear F n - Ψ with hΦ
  have hΦa (a : Fin n → A) (x : M) : Φ a x =
      ∑ k : Fin (n + 1), F (n - k) (fun l => a ⟨k + l, by omega⟩)
          (MM.toUngradedAInfinityRightModule.act k (fun l => a ⟨l, by omega⟩) x) +
        ∑ k : Fin (n + 1), NN.toUngradedAInfinityRightModule.act (n - k)
          (fun l => a ⟨k + l, by omega⟩) (F k (fun l => a ⟨l, by omega⟩) x) +
        ungradedStasheffDiff F d n a x + ungradedStasheffMul F n a x - Ψ a x := by
    simp only [hΦ, _root_.sub_apply, LinearMap.sub_apply, _root_.add_apply, LinearMap.add_apply,
      _root_.sum_apply, LinearMap.sum_apply, MultilinearMap.compSplit_apply,
      ungradedStasheffDiffMultilinear_apply, ungradedStasheffMulMultilinear_apply]
  rw [← sub_eq_zero, ← hΦa, MultilinearMap.eq_zero_of_forall_evalNat_apply_eq_zero (𝒜 := 𝒜)
    (Φ := Φ) MM.grading fun {x e} hx deg b hb => ?_, _root_.zero_apply, LinearMap.zero_apply]
  rw [evalNat_def, hΦa, sub_eq_zero]
  exact hF hx deg b hb

/-- **The relations of a morphism over a DG algebra in characteristic two**, on homogeneous inputs:
the unsuspended module-morphism equation of length `n` is the relation of length `n` of a morphism
of ungraded `A∞` modules. -/
private theorem ungradedRelation_of_mem [CharP R 2] (f : AInfinityRightModuleHom MM NN) (n : ℕ)
    {x : M} {e : ℤ} (hx : x ∈ MM.grading.piece e) (deg : ℕ → ℤ) (b : ℕ → A)
    (hb : ∀ i < n, b i ∈ 𝒜 (deg i)) :
    ∑ k : Fin (n + 1), f.ungradedMap (n - k) (fun l => b (k + l))
        (MM.toUngradedAInfinityRightModule.act k (fun l => b l) x) +
      ∑ k : Fin (n + 1), NN.toUngradedAInfinityRightModule.act (n - k) (fun l => b (k + l))
        (f.ungradedMap k (fun l => b l) x) +
      ungradedStasheffDiff f.ungradedMap d n (fun i : Fin n => b i) x +
      ungradedStasheffMul f.ungradedMap n (fun i : Fin n => b i) x = 0 := by
  have hE := f.componentEquation n hx deg b fun i hi =>
    h.mem_toAInfinityAlgebra_grading_piece.2 (hb i hi)
  -- In characteristic two every sign `(-1) ^ k` acts trivially.
  simp only [negOnePowCast_smul_eq_self_of_charTwo] at hE
  -- The terms collapsing a block are the differential terms and the product terms, and the
  -- remaining terms of the ungraded relation are those of the unsuspended equation.
  rw [h.sum_range_sum_Icc_evalNat_replaceBlock_m (fun k => f.component k x) n b] at hE
  rw [ungradedRelation_eq_sum_evalNat _ _ f.ungradedMap_apply, hE]
  -- Each remaining term appears twice.
  set S := ∑ k ∈ range (n + 1),
    evalNat (f.component (n - k) (evalNat (MM.m (k + 1) x) b)) fun j => b (k + j)
  set D := ungradedStasheffDiff (fun k => f.component k x) d n fun i : Fin n => b i
  set Mu := ungradedStasheffMul (fun k => f.component k x) n fun i : Fin n => b i
  calc S + (S + (D + Mu)) + D + Mu = (S + S) + ((D + D) + (Mu + Mu)) := by abel
    _ = 0 := by simp only [add_self_eq_zero_of_charTwo R]

/-- **Forgetting the grading of a morphism of right `A∞` modules in characteristic two.** Over a
ring of characteristic two, a morphism `f` of `ℤ`-graded right `A∞` modules over a nonunital DG
algebra `(A, d)` is a morphism of the ungraded `A∞` modules
(`TauCeti.AInfinityRightModule.toUngradedAInfinityRightModule`) with the same components:
`f_{n+1}(x, a₁, …, aₙ)` is `f.component n x a`
(`TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_map`). Its relations are the
unsuspended module-morphism equations, whose signs disappear in characteristic two; they hold on
homogeneous inputs, hence on all inputs by multilinearity. -/
noncomputable def toUngradedAInfinityRightModuleHom [CharP R 2]
    (f : AInfinityRightModuleHom MM NN) :
    UngradedAInfinityRightModuleHom MM.toUngradedAInfinityRightModule
      NN.toUngradedAInfinityRightModule where
  map := f.ungradedMap
  stasheff n a x := by
    rw [ungradedRelation_eq_of_mem f.ungradedMap n 0 (fun hx deg b hb => ?_), _root_.zero_apply,
      LinearMap.zero_apply]
    rw [_root_.zero_apply, LinearMap.zero_apply]
    exact f.ungradedRelation_of_mem n hx deg b hb

/-- The component `f_{n+1}` of the ungraded morphism is the unsuspended component of `f` with `n`
algebra inputs. -/
@[simp]
theorem toUngradedAInfinityRightModuleHom_map [CharP R 2] (f : AInfinityRightModuleHom MM NN)
    (n : ℕ) (a : Fin n → A) (x : M) :
    f.toUngradedAInfinityRightModuleHom.map n a x = f.component n x a :=
  f.ungradedMap_apply n a x

/-- The first component of the ungraded morphism is the linear part of `f`. -/
theorem toUngradedAInfinityRightModuleHom_map_zero [CharP R 2] (f : AInfinityRightModuleHom MM NN)
    (a : Fin 0 → A) (x : M) :
    f.toUngradedAInfinityRightModuleHom.map 0 a x = f.linearPart x := by
  rw [toUngradedAInfinityRightModuleHom_map, component_zero_apply]

/-! ### Functoriality -/

/-- **Forgetting the grading preserves identities.** -/
@[simp]
theorem toUngradedAInfinityRightModuleHom_id [CharP R 2] :
    (AInfinityRightModuleHom.id MM).toUngradedAInfinityRightModuleHom =
      UngradedAInfinityRightModuleHom.id MM.toUngradedAInfinityRightModule := by
  ext n a x
  cases n with
  | zero =>
    rw [toUngradedAInfinityRightModuleHom_map_zero, linearPart_id,
      UngradedAInfinityRightModuleHom.id_map_zero, LinearMap.id_apply]
  | succ n =>
    rw [toUngradedAInfinityRightModuleHom_map, component_id_of_pos MM n.succ_pos,
      UngradedAInfinityRightModuleHom.id_map_add_one]
    simp only [LinearMap.zero_apply, _root_.zero_apply]

/-- On homogeneous inputs in characteristic two, the component of a composite with `n` algebra
inputs is `∑_{i + j = n} g_{j+1}(f_{i+1}(x, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`. -/
private theorem evalNat_component_comp_of_mem [CharP R 2] (g : AInfinityRightModuleHom NN PP)
    (f : AInfinityRightModuleHom MM NN) (n : ℕ) {x : M} {e : ℤ} (hx : x ∈ MM.grading.piece e)
    (deg : ℕ → ℤ) (b : ℕ → A) (hb : ∀ i < n, b i ∈ 𝒜 (deg i)) :
    evalNat ((g.comp f).component n x) b = ∑ k ∈ range (n + 1),
      evalNat (g.component (n - k) (evalNat (f.component k x) b)) fun j => b (k + j) := by
  have hb' (i : ℕ) (hi : i < n) := h.mem_toAInfinityAlgebra_grading_piece.2 (hb i hi)
  have hc := (g.comp f).taylor_tmul_of_tprod_of_mem n hx deg b hb'
  rw [taylor_comp, LinearMap.comp_apply, barMap_tmul_of_tprod, map_sum,
    Finset.sum_congr rfl fun k hk ↦
      f.apply_taylor_subword_of_mem (h := fun r ↦ g.component r) g.taylor_tmul_of_tprod
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hx deg b hb'] at hc
  -- In characteristic two every sign `(-1) ^ k` acts trivially.
  simpa only [negOnePowCast_smul_eq_self_of_charTwo] using hc.symm

/-- **Forgetting the grading preserves composition.** -/
@[simp]
theorem toUngradedAInfinityRightModuleHom_comp [CharP R 2] (g : AInfinityRightModuleHom NN PP)
    (f : AInfinityRightModuleHom MM NN) :
    (g.comp f).toUngradedAInfinityRightModuleHom =
      g.toUngradedAInfinityRightModuleHom.comp f.toUngradedAInfinityRightModuleHom := by
  refine UngradedAInfinityRightModuleHom.ext (funext fun n => ?_)
  -- Both sides are multilinear in the algebra inputs; compare them on homogeneous inputs.
  rw [← sub_eq_zero]
  refine MultilinearMap.eq_zero_of_forall_evalNat_apply_eq_zero (𝒜 := 𝒜) MM.grading
    fun {x e} hx deg b hb => ?_
  rw [evalNat_def, _root_.sub_apply, LinearMap.sub_apply, sub_eq_zero,
    toUngradedAInfinityRightModuleHom_map, UngradedAInfinityRightModuleHom.comp_map_apply,
    ← evalNat_def, evalNat_component_comp_of_mem g f n hx deg b hb]
  simp only [toUngradedAInfinityRightModuleHom_map]
  exact (MultilinearMap.sum_fin_apply_apply_eq_sum_range_evalNat (fun j => g.component j)
    (fun k => f.component k x) n b).symm

/-! ### Homotopies -/

namespace Homotopy

section UngradedMap

variable {AA : AInfinityAlgebra R A} {MM : AInfinityRightModule AA M}
  {NN : AInfinityRightModule AA N} {f g : AInfinityRightModuleHom MM NN} (H : Homotopy f g)

/-- The unsuspended component `h_{n+1}` of a homotopy of right `A∞` module morphisms, with its `n`
algebra inputs first: a multilinear map in the algebra inputs with values in the linear maps
between the modules. This is the form of the components of a homotopy of morphisms of ungraded
`A∞` modules (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy`). -/
noncomputable def ungradedMap (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N) :=
  (H.component n).flipMultilinear

@[simp]
theorem ungradedMap_apply (n : ℕ) (a : Fin n → A) (x : M) :
    H.ungradedMap n a x = H.component n x a :=
  (H.component n).flipMultilinear_apply_apply a x

end UngradedMap

variable [CharP R 2] {f g : AInfinityRightModuleHom MM NN}

/-- **The relations of a homotopy over a DG algebra in characteristic two**, on homogeneous
inputs: the unsuspended homotopy equation of length `n` is the relation of length `n` of a homotopy
of morphisms of ungraded `A∞` modules. -/
private theorem ungradedRelation_of_mem (H : Homotopy f g) (n : ℕ)
    {x : M} {e : ℤ} (hx : x ∈ MM.grading.piece e) (deg : ℕ → ℤ) (b : ℕ → A)
    (hb : ∀ i < n, b i ∈ 𝒜 (deg i)) :
    ∑ k : Fin (n + 1), H.ungradedMap (n - k) (fun l => b (k + l))
        (MM.toUngradedAInfinityRightModule.act k (fun l => b l) x) +
      ∑ k : Fin (n + 1), NN.toUngradedAInfinityRightModule.act (n - k) (fun l => b (k + l))
        (H.ungradedMap k (fun l => b l) x) +
      ungradedStasheffDiff H.ungradedMap d n (fun i : Fin n => b i) x +
      ungradedStasheffMul H.ungradedMap n (fun i : Fin n => b i) x =
    f.ungradedMap n (fun i : Fin n => b i) x + g.ungradedMap n (fun i : Fin n => b i) x := by
  have hE := H.componentEquation n hx deg b fun i hi =>
    h.mem_toAInfinityAlgebra_grading_piece.2 (hb i hi)
  -- In characteristic two every sign `(-1) ^ k` acts trivially, and `f - g = f + g`.
  simp only [negOnePowCast_smul_eq_self_of_charTwo, sub_eq_add_neg, neg_eq_self_of_charTwo R]
    at hE
  -- The terms collapsing a block are the differential terms and the product terms, and the
  -- remaining terms of the ungraded relation are those of the unsuspended equation.
  rw [h.sum_range_sum_Icc_evalNat_replaceBlock_m (fun k => H.component k x) n b] at hE
  rw [ungradedRelation_eq_sum_evalNat _ _ H.ungradedMap_apply, f.ungradedMap_apply,
    g.ungradedMap_apply, ← evalNat_def, ← evalNat_def, hE]
  abel

/-- **Forgetting the grading of a homotopy in characteristic two.** Over a ring of characteristic
two, a homotopy `H` between morphisms `f` and `g` of `ℤ`-graded right `A∞` modules over a nonunital
DG algebra `(A, d)` is a homotopy between the ungraded morphisms
`f.toUngradedAInfinityRightModuleHom` and `g.toUngradedAInfinityRightModuleHom`, with the same
components: `h_{n+1}(x, a₁, …, aₙ)` is `H.component n x a`
(`TauCeti.AInfinityRightModuleHom.Homotopy.toUngradedHomotopy_map`). Its relations are the
unsuspended homotopy equations, whose signs disappear in characteristic two; they hold on
homogeneous inputs, hence on all inputs by multilinearity. -/
noncomputable def toUngradedHomotopy (H : Homotopy f g) :
    UngradedAInfinityRightModuleHom.Homotopy f.toUngradedAInfinityRightModuleHom
      g.toUngradedAInfinityRightModuleHom where
  map := H.ungradedMap
  stasheff n a x := by
    rw [toUngradedAInfinityRightModuleHom_map, toUngradedAInfinityRightModuleHom_map,
      ← f.ungradedMap_apply, ← g.ungradedMap_apply, ← LinearMap.add_apply, ← _root_.add_apply]
    refine ungradedRelation_eq_of_mem H.ungradedMap n _ (fun hx deg b hb => ?_) a x
    rw [_root_.add_apply, LinearMap.add_apply]
    exact H.ungradedRelation_of_mem n hx deg b hb

/-- The component `h_{n+1}` of the ungraded homotopy is the unsuspended component of `H` with `n`
algebra inputs. -/
@[simp]
theorem toUngradedHomotopy_map (H : Homotopy f g) (n : ℕ) (a : Fin n → A) (x : M) :
    H.toUngradedHomotopy.map n a x = H.component n x a :=
  H.ungradedMap_apply n a x

/-- **Forgetting the grading preserves the zero homotopy.** -/
@[simp]
theorem toUngradedHomotopy_refl (f : AInfinityRightModuleHom MM NN) :
    (refl f).toUngradedHomotopy =
      UngradedAInfinityRightModuleHom.Homotopy.refl f.toUngradedAInfinityRightModuleHom := by
  ext n a x
  simp

/-- **Forgetting the grading preserves reversal of homotopies.** In characteristic two the
reversed graded homotopy, with negated components, has the same components as `H`. -/
@[simp]
theorem toUngradedHomotopy_symm (H : Homotopy f g) :
    H.symm.toUngradedHomotopy = H.toUngradedHomotopy.symm := by
  ext n a x
  simp [neg_eq_self_of_charTwo R]

/-- **Forgetting the grading preserves concatenation of homotopies.** -/
@[simp]
theorem toUngradedHomotopy_trans {k : AInfinityRightModuleHom MM NN} (H : Homotopy f g)
    (H' : Homotopy g k) :
    (H.trans H').toUngradedHomotopy = H.toUngradedHomotopy.trans H'.toUngradedHomotopy := by
  ext n a x
  simp

/-- On homogeneous inputs in characteristic two, the component of a postcomposed homotopy with `n`
algebra inputs is `∑_{i + j = n} l_{j+1}(h_{i+1}(x, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`. -/
private theorem evalNat_component_compRight_of_mem (H : Homotopy f g)
    (l : AInfinityRightModuleHom NN PP) (n : ℕ) {x : M} {e : ℤ} (hx : x ∈ MM.grading.piece e)
    (deg : ℕ → ℤ) (b : ℕ → A) (hb : ∀ i < n, b i ∈ 𝒜 (deg i)) :
    evalNat ((H.compRight l).component n x) b = ∑ k ∈ range (n + 1),
      evalNat (l.component (n - k) (evalNat (H.component k x) b)) fun j => b (k + j) := by
  have hb' (i : ℕ) (hi : i < n) := h.mem_toAInfinityAlgebra_grading_piece.2 (hb i hi)
  have hc := (H.compRight l).taylor_tmul_of_tprod_of_mem n hx deg b hb'
  rw [taylor_compRight, LinearMap.comp_apply, Homotopy.barMap_tmul_of_tprod, map_sum,
    Finset.sum_congr rfl fun k hk ↦
      AInfinityRightModule.apply_comp_subword_of_mem
        (f := fun r ↦ H.component r) (h := fun r ↦ l.component r) H.taylor_tmul_of_tprod
        (fun r y p hy c dc hc ↦ by
          simpa only [sub_eq_add_neg, add_comm (-1 : ℤ), add_assoc] using
            H.component_mem_piece r hy c dc hc)
        l.taylor_tmul_of_tprod (q := -1) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hx deg b
        hb'] at hc
  -- In characteristic two every sign `(-1) ^ k` acts trivially.
  simpa only [negOnePowCast_smul_eq_self_of_charTwo] using hc.symm

/-- On homogeneous inputs in characteristic two, the component of a precomposed homotopy with `n`
algebra inputs is `∑_{i + j = n} h_{j+1}(l_{i+1}(x, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`. -/
private theorem evalNat_component_compLeft_of_mem {L : Type*} [AddCommGroup L] [Module R L]
    {LL : AInfinityRightModule h.toAInfinityAlgebra L} (H : Homotopy f g)
    (l : AInfinityRightModuleHom LL MM) (n : ℕ) {x : L} {e : ℤ} (hx : x ∈ LL.grading.piece e)
    (deg : ℕ → ℤ) (b : ℕ → A) (hb : ∀ i < n, b i ∈ 𝒜 (deg i)) :
    evalNat ((H.compLeft l).component n x) b = ∑ k ∈ range (n + 1),
      evalNat (H.component (n - k) (evalNat (l.component k x) b)) fun j => b (k + j) := by
  have hb' (i : ℕ) (hi : i < n) := h.mem_toAInfinityAlgebra_grading_piece.2 (hb i hi)
  have hc := (H.compLeft l).taylor_tmul_of_tprod_of_mem n hx deg b hb'
  rw [taylor_compLeft, LinearMap.comp_apply, AInfinityRightModuleHom.barMap_tmul_of_tprod, map_sum,
    Finset.sum_congr rfl fun k hk ↦
      l.apply_taylor_subword_of_mem (h := fun r ↦ H.component r) H.taylor_tmul_of_tprod
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hx deg b hb'] at hc
  -- In characteristic two every sign `(-1) ^ k` acts trivially.
  simpa only [negOnePowCast_smul_eq_self_of_charTwo] using hc.symm

/-- **Forgetting the grading preserves postcomposition of homotopies.** The two homotopies are
between morphisms which agree by
`TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_comp` but are not the same
terms, so their components are compared. -/
theorem toUngradedHomotopy_compRight_map (H : Homotopy f g) (l : AInfinityRightModuleHom NN PP) :
    (H.compRight l).toUngradedHomotopy.map =
      (H.toUngradedHomotopy.compRight l.toUngradedAInfinityRightModuleHom).map := by
  funext n
  -- Both sides are multilinear in the algebra inputs; compare them on homogeneous inputs.
  rw [← sub_eq_zero]
  refine MultilinearMap.eq_zero_of_forall_evalNat_apply_eq_zero (𝒜 := 𝒜) MM.grading
    fun {x e} hx deg b hb => ?_
  rw [evalNat_def, _root_.sub_apply, LinearMap.sub_apply, sub_eq_zero, toUngradedHomotopy_map,
    UngradedAInfinityRightModuleHom.Homotopy.compRight_map_apply, ← evalNat_def,
    evalNat_component_compRight_of_mem H l n hx deg b hb]
  simp only [toUngradedHomotopy_map, toUngradedAInfinityRightModuleHom_map]
  exact (MultilinearMap.sum_fin_apply_apply_eq_sum_range_evalNat (fun j => l.component j)
    (fun k => H.component k x) n b).symm

/-- **Forgetting the grading preserves precomposition of homotopies.** As for postcomposition, the
components are compared. -/
theorem toUngradedHomotopy_compLeft_map {L : Type*} [AddCommGroup L] [Module R L]
    {LL : AInfinityRightModule h.toAInfinityAlgebra L} (H : Homotopy f g)
    (l : AInfinityRightModuleHom LL MM) :
    (H.compLeft l).toUngradedHomotopy.map =
      (H.toUngradedHomotopy.compLeft l.toUngradedAInfinityRightModuleHom).map := by
  funext n
  -- Both sides are multilinear in the algebra inputs; compare them on homogeneous inputs.
  rw [← sub_eq_zero]
  refine MultilinearMap.eq_zero_of_forall_evalNat_apply_eq_zero (𝒜 := 𝒜) LL.grading
    fun {x e} hx deg b hb => ?_
  rw [evalNat_def, _root_.sub_apply, LinearMap.sub_apply, sub_eq_zero, toUngradedHomotopy_map,
    UngradedAInfinityRightModuleHom.Homotopy.compLeft_map_apply, ← evalNat_def,
    evalNat_component_compLeft_of_mem H l n hx deg b hb]
  simp only [toUngradedHomotopy_map, toUngradedAInfinityRightModuleHom_map]
  exact (MultilinearMap.sum_fin_apply_apply_eq_sum_range_evalNat (fun j => H.component j)
    (fun k => l.component k x) n b).symm

end Homotopy

end AInfinityRightModuleHom

end TauCeti
