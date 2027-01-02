/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.Killing
public import TauCeti.LinearAlgebra.Eigenspace.Nonneg
import TauCeti.Algebra.Lie.Basic
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Module.Filtration.GenEigenspace
import TauCeti.Algebra.Module.Torsion.Hom
import TauCeti.LinearAlgebra.Eigenspace.IntCast
import TauCeti.LinearAlgebra.Graded.Nilpotent

/-!
# Simultaneous eigenvectors of a subalgebra

Let `H` be a subalgebra of a Lie algebra `L` acting on a module `M`. A vector `v` on which every
element of `H` acts by a scalar is a **simultaneous eigenvector**, its eigenvalue being the
function `chi : H → R` that records those scalars. This file collects facts about such a vector.
When `H` is nilpotent, it lies in the generalized weight space of its eigenvalue. And applying to
it an eigenvector `f` of the adjoint action shifts its eigenvalue by that of `f`, once per
application; this second fact is stated both for the whole subalgebra `H`, as a statement about
weight spaces, and for one element of `L` at a time, where it needs no subalgebra at all.

Both are stated over a commutative ring; only the generalized-weight-space result,
`TauCeti.mem_genWeightSpace_of_forall_lie_eq_smul`, assumes the subalgebra is nilpotent. The
Cartan subalgebra of a Lie algebra with non-degenerate Killing form, where the eigenvalue of `f`
is a root, is the case the weight theory uses, and
`TauCeti.lie_pow_toEnd_eq_smul_of_mem_rootSpace` records it.

The eigenvalue of a nonzero simultaneous eigenvector is a linear functional on `H`, over a domain
acting on a torsion-free module. Over a field, a finite-dimensional subspace contains simultaneous
eigenvectors of only finitely many eigenvalues.

For an arbitrary family of elements of `L`, the bracket adds simultaneous eigenvalues: those of
the adjoint action on `L` to those of the action on a Lie module. Consequently, the bracket carries
the sums of the simultaneous eigenspaces with eigenvalues in any additive subsemigroup, such as the
set of all integral eigenvalues, in `L` and in a module into the latter sum; for the adjoint
module, such a sum is closed under the bracket. An automorphism whose inverse acts on the family
by a coreflection `Hₖ ↦ Hₖ - CMₖᵢ • Hᵢ` carries each simultaneous eigenspace into the one of the
correspondingly reflected eigenvalues.

These shifts make every element of positive degree act nilpotently: on a Noetherian module that is
torsion-free as an abelian group, such as a finite-dimensional vector space in characteristic zero,
the action of a sum of `ad h`-eigenvectors of positive integer eigenvalues raises the eigenvalue of
the commutator with the action of `h` on the endomorphisms of the module, and only finitely many
integer eigenvalues occur there. No assumption on the eigenvalues of `h` on the module is needed.
This is how the elements of the positive nilradical of a Borel subalgebra are seen to act
nilpotently, through the principal grading.

Dually, a linear functional, or more generally a linear map, that precomposition with the action of
an element scales by `c` detects weights: it vanishes on a generalized weight vector if the
difference of `c` and the value of the weight is regular on its codomain. If the ring has no zero
divisors and the codomain is torsion-free, it can thus be nonzero there only if `c` is the value of
the weight. For a linear functional `φ`, the condition is the equation `⁅x, φ⁆ = -c • φ` for the
contragredient action, so a nonzero `φ` is an eigenvector of eigenvalue `-c`. This is how a weight
is read off a coordinate of a vector in an explicit model.

## Main results

* `TauCeti.lie_mem_iInf_eigenspace_toEnd_add`: for any family of elements, the bracket adds the
  simultaneous adjoint eigenvalues to the simultaneous eigenvalues on a Lie module.
* `TauCeti.lie_mem_biSup_iInf_eigenspace_toEnd`: the bracket respects the sums of simultaneous
  eigenspaces with eigenvalues in an additive subsemigroup; for the adjoint module, such a sum is
  closed under the bracket.
* `LieAlgebra.lie_mem_nonnegEigenspaces_ad`: in particular, the sum of the eigenspaces of `ad h`
  with nonnegative eigenvalue is closed under the bracket.
* `TauCeti.lie_mem_biSup_iInf_eigenspace_toEnd_intCast`: the same for integral eigenvalues in an
  additive subsemigroup.
* `TauCeti.lie_mem_iSup_iInf_eigenspace_toEnd`: the same for all integral eigenvalues.
* `TauCeti.lie_mem_iSup_eigenspace_toEnd_add`: the bracket adds the degrees of the filtrations of
  `L` and of a module by the integer eigenvalues of `h`.
* `TauCeti.mem_iSup_eigenspace_of_add_lie_eq_smul`: over a field, if `h` is diagonalizable with
  integer eigenvalues and `u` is a sum of `ad h`-eigenvectors with positive integer eigenvalues,
  then an eigenvector of `h + u` with eigenvalue `n` lies in the sum of the eigenspaces of `h` at
  the integers `m ≥ n`.
* `LieEquiv.apply_mem_iInf_eigenspace_of_symm_apply`: an automorphism whose inverse acts on the
  family by a coreflection carries simultaneous eigenspaces to those of the reflected eigenvalues.
* `TauCeti.mem_genWeightSpace_of_forall_lie_eq_smul`: a simultaneous eigenvector of `H` lies in the
  generalized weight space of its eigenvalue, at nilpotency index one.
* `TauCeti.genWeightSpace_ne_bot_of_forall_lie_eq_smul`: the eigenvalue of a nonzero simultaneous
  eigenvector of a nilpotent Lie algebra is a weight.
* `TauCeti.mem_weightSpace_of_forall_apply_eq_zero`: for a jointly injective family of linear maps
  that the action scales, a vector lies in the weight space of `chi` if only the maps of weight
  `chi` are nonzero on it.
* `TauCeti.exists_dual_eq_of_forall_lie_eq_smul`: the eigenvalue of a nonzero simultaneous
  eigenvector of a submodule of `L`, over a domain acting on a torsion-free module, is linear.
* `TauCeti.finite_setOf_exists_mem_lie_eq_smul`: over a field, only finitely many eigenvalues occur
  among the simultaneous eigenvectors in a finite-dimensional subspace.
* `TauCeti.lie_mem_weightSpace_of_mem_weightSpace`: if `H` acts on `f` by `psi` under the adjoint
  action, then `f` carries the weight space of `chi` into that of `psi + chi`.
* `TauCeti.lie_mem_eigenspace_toEnd_add`: for a single `h : L`, an `ad h`-eigenvector of
  eigenvalue `a` maps an `h`-eigenvector of eigenvalue `b` in a module to one of eigenvalue
  `a + b`.
* `TauCeti.lie_pow_toEnd_eq_smul`: for a single `x : L`, applying an `x`-eigenvector `f` of
  eigenvalue `c` to an `x`-eigenvector of eigenvalue `a`, `k` times, gives an `x`-eigenvector of
  eigenvalue `a + k c`.
* `TauCeti.isNilpotent_toEnd_of_mem_iSup_eigenspace_ad`: a sum of `ad h`-eigenvectors with positive
  integer eigenvalues acts nilpotently on a Noetherian module that is torsion-free as an abelian
  group.
* `TauCeti.apply_eq_zero_of_mem_genWeightSpace`: dually, a linear map `φ`, such as a linear
  functional, with `φ ⁅x, m⁆ = c • φ m` for all `m` vanishes on the generalized weight space of
  `chi` if `c - chi x` is regular on the codomain.
* `TauCeti.apply_eq_of_mem_genWeightSpace`: such a `φ` to a torsion-free module over a ring without
  zero divisors, if it does not vanish on a generalized weight vector of weight `chi`, forces
  `chi x = c`.
* `TauCeti.lie_pow_toEnd_eq_smul_of_mem_rootSpace`: the specialization of the shift to a vector of
  the root space of `psi`, which is an adjoint eigenvector of weight `psi` by
  `LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace`.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v w

section AdjointFamily

variable {B R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {H : B → L}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- **The bracket adds eigenvalues.** If `x` is an eigenvector of `ad h` of eigenvalue `a` and `v`
is an eigenvector of `h` acting on a Lie module of eigenvalue `b`, then `⁅x, v⁆` is an eigenvector
of `h` of eigenvalue `a + b`. -/
theorem lie_mem_eigenspace_toEnd_add {h x : L} {v : M} {a b : R}
    (hx : x ∈ (ad R L h).eigenspace a) (hv : v ∈ (toEnd R L M h).eigenspace b) :
    ⁅x, v⁆ ∈ (toEnd R L M h).eigenspace (a + b) := by
  rw [Module.End.mem_eigenspace_iff, ad_apply] at hx
  rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply] at hv ⊢
  rw [leibniz_lie h x v, hx, hv, smul_lie, lie_smul, add_smul]

/-- The bracket of a simultaneous eigenvector of the `ad Hᵢ` of eigenvalues `χ` with a
simultaneous eigenvector of the `Hᵢ` acting on a Lie module, of eigenvalues `ψ`, is a simultaneous
eigenvector of eigenvalues `χ + ψ`, by the Leibniz rule. -/
theorem lie_mem_iInf_eigenspace_toEnd_add {χ ψ : B → R} {x : L} {m : M}
    (hx : x ∈ ⨅ i, (ad R L (H i)).eigenspace (χ i))
    (hm : m ∈ ⨅ i, (toEnd R L M (H i)).eigenspace (ψ i)) :
    ⁅x, m⁆ ∈ ⨅ i, (toEnd R L M (H i)).eigenspace (χ i + ψ i) := by
  simp only [Submodule.mem_iInf] at hx hm ⊢
  exact fun i ↦ lie_mem_eigenspace_toEnd_add (hx i) (hm i)

/-- For an additive subsemigroup `S` of eigenvalue families, the bracket carries the sum of the
simultaneous eigenspaces of the `ad Hᵢ` with eigenvalues in `S`, applied to the sum of the
simultaneous eigenspaces of the `Hᵢ` acting on a Lie module with eigenvalues in `S`, into the
latter, since the bracket adds eigenvalues. For the adjoint module, this says that the sum of the
simultaneous eigenspaces of the `ad Hᵢ` with eigenvalues in `S` is closed under the bracket. -/
theorem lie_mem_biSup_iInf_eigenspace_toEnd {S : AddSubsemigroup (B → R)} {x : L} {m : M}
    (hx : x ∈ ⨆ χ ∈ S, ⨅ i, (ad R L (H i)).eigenspace (χ i))
    (hm : m ∈ ⨆ χ ∈ S, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i)) :
    ⁅x, m⁆ ∈ ⨆ χ ∈ S, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i) := by
  rw [iSup_subtype'] at hx hm ⊢
  induction hx using Submodule.iSup_induction' with
  | mem χ x hx =>
    induction hm using Submodule.iSup_induction' with
    | mem ψ m hm =>
      refine Submodule.mem_iSup_of_mem ⟨χ + ψ, add_mem χ.property ψ.property⟩ ?_
      simpa only [Pi.add_apply] using lie_mem_iInf_eigenspace_toEnd_add hx hm
    | zero => simp
    | add m₁ m₂ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
  | zero => simp
  | add x₁ x₂ _ _ h₁ h₂ => rw [add_lie]; exact add_mem h₁ h₂

/-- **The sum of the eigenspaces of `ad h` with nonnegative eigenvalue is closed under the
bracket**: this is `TauCeti.lie_mem_biSup_iInf_eigenspace_toEnd` for the single element `h` and the
nonnegative eigenvalues. -/
theorem _root_.LieAlgebra.lie_mem_nonnegEigenspaces_ad [PartialOrder R] [IsOrderedAddMonoid R]
    {h x y : L} (hx : x ∈ (ad R L h).nonnegEigenspaces) (hy : y ∈ (ad R L h).nonnegEigenspaces) :
    ⁅x, y⁆ ∈ (ad R L h).nonnegEigenspaces := by
  have e : (ad R L h).nonnegEigenspaces = ⨆ χ ∈ (⟨{χ : Unit → R | 0 ≤ χ ()},
      fun ha hb ↦ add_nonneg ha hb⟩ : AddSubsemigroup (Unit → R)),
      ⨅ _ : Unit, (ad R L h).eigenspace (χ ()) := by
    simp only [Module.End.nonnegEigenspaces_def, iInf_const]
    exact ((Equiv.funUnique Unit R).iSup_congr fun _ ↦ rfl).symm
  rw [e] at hx hy ⊢
  exact lie_mem_biSup_iInf_eigenspace_toEnd hx hy

/-- For an additive subsemigroup `S` of integral eigenvalue families, the bracket carries the sum of
the simultaneous eigenspaces of the `ad Hᵢ` with eigenvalues in `S`, applied to the sum of the
simultaneous eigenspaces of the `Hᵢ` acting on a Lie module with eigenvalues in `S`, into the
latter. This is `TauCeti.lie_mem_biSup_iInf_eigenspace_toEnd` for the image of `S` under the
integer cast. -/
theorem lie_mem_biSup_iInf_eigenspace_toEnd_intCast {S : AddSubsemigroup (B → ℤ)} {x : L} {m : M}
    (hx : x ∈ ⨆ χ ∈ S, ⨅ i, (ad R L (H i)).eigenspace (χ i : R))
    (hm : m ∈ ⨆ χ ∈ S, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i : R)) :
    ⁅x, m⁆ ∈ ⨆ χ ∈ S, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i : R) := by
  set S' := S.map (AddMonoidHom.compLeft (Int.castAddHom R) B).toAddHom
  have hL : ⨆ χ ∈ S, ⨅ i, (ad R L (H i)).eigenspace (χ i : R) =
      ⨆ χ ∈ S', ⨅ i, (ad R L (H i)).eigenspace (χ i) := by
    simp [S', iSup_and, iSup_comm (ι := B → R)]
  have hM : ⨆ χ ∈ S, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i : R) =
      ⨆ χ ∈ S', ⨅ i, (toEnd R L M (H i)).eigenspace (χ i) := by
    simp [S', iSup_and, iSup_comm (ι := B → R)]
  rw [hL] at hx
  rw [hM] at hm ⊢
  exact lie_mem_biSup_iInf_eigenspace_toEnd hx hm

/-- The bracket carries the sum of the simultaneous eigenspaces of the `ad Hᵢ` with integral
eigenvalues, applied to the sum of the simultaneous eigenspaces of the `Hᵢ` acting on a Lie module
with integral eigenvalues, into the latter, since the bracket adds eigenvalues. For the adjoint
module, this says that the sum of the simultaneous eigenspaces of the `ad Hᵢ` with integral
eigenvalues is closed under the bracket. -/
theorem lie_mem_iSup_iInf_eigenspace_toEnd {x : L} {m : M}
    (hx : x ∈ ⨆ χ : B → ℤ, ⨅ i, (ad R L (H i)).eigenspace (χ i : R))
    (hm : m ∈ ⨆ χ : B → ℤ, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i : R)) :
    ⁅x, m⁆ ∈ ⨆ χ : B → ℤ, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i : R) := by
  simpa using lie_mem_biSup_iInf_eigenspace_toEnd_intCast (S := ⊤) (by simpa using hx)
    (by simpa using hm)

/-- **The bracket adds degrees in the filtrations by integer eigenvalues.** If `x` is a sum of
eigenvectors of `ad h` with integer eigenvalues at least `a`, and `m` is a sum of eigenvectors of
`h` with integer eigenvalues at least `n`, then `⁅x, m⁆` is a sum of eigenvectors of `h` with
integer eigenvalues at least `a + n`. -/
theorem lie_mem_iSup_eigenspace_toEnd_add {h x : L} {m : M} {a n : ℤ}
    (hx : x ∈ ⨆ (j : ℤ) (_ : a ≤ j), (ad R L h).eigenspace (j : R))
    (hm : m ∈ ⨆ (i : ℤ) (_ : n ≤ i), (toEnd R L M h).eigenspace (i : R)) :
    ⁅x, m⁆ ∈ ⨆ (i : ℤ) (_ : a + n ≤ i), (toEnd R L M h).eigenspace (i : R) := by
  rw [iSup_subtype'] at hx hm
  refine lie_mem_of_mem_iSup _ _ _ (fun j i x hx m hm ↦ ?_) hx hm
  refine Submodule.mem_iSup_of_mem (j + i : ℤ) (Submodule.mem_iSup_of_mem
    (add_le_add j.property i.property) ?_)
  simpa only [Int.cast_add] using lie_mem_eigenspace_toEnd_add hx hm

/-- **Perturbation by an element of positive degree.** Suppose that the eigenspaces of `h` on `V` at
the integers span `V`, and that `u` is a sum of eigenvectors of `ad h` with positive integer
eigenvalues. Then an eigenvector of `h + u` with eigenvalue `n` lies in the sum of the eigenspaces
of `h` at the integers `m ≥ n`. -/
theorem mem_iSup_eigenspace_of_add_lie_eq_smul {k L V : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V] {h u : L}
    (hh : ⨆ n : ℤ, (toEnd k L V h).eigenspace (n : k) = ⊤)
    (hu : u ∈ ⨆ (j : ℤ) (_ : 0 < j), (ad k L h).eigenspace (j : k)) {n : ℤ} {w : V}
    (hw : ⁅h + u, w⁆ = (n : k) • w) :
    w ∈ ⨆ (m : ℤ) (_ : n ≤ m), (toEnd k L V h).eigenspace (m : k) := by
  obtain _ | ⟨p, _, _⟩ := CharP.exists' k; swap
  · rw [End.iSup_eigenspace_intCast_ge_eq p, hh]
    exact Submodule.mem_top
  let F (a : ℤ) : Submodule k V := ⨆ (m : ℤ) (_ : a ≤ m), (toEnd k L V h).eigenspace (m : k)
  have hF (a : ℤ) {v : V} (hv : v ∈ F a) : ⁅h, v⁆ - (a : k) • v ∈ F (a + 1) := by
    refine (iSup₂_le fun m hm v hv ↦ ?_ :
      F a ≤ (F (a + 1)).comap (toEnd k L V h - (a : k) • LinearMap.id)) hv
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      End.mem_eigenspace_iff.mp hv, ← sub_smul]
    rcases hm.eq_or_lt with rfl | hm
    · rw [sub_self, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm hv))
  have hu' : u ∈ ⨆ (j : ℤ) (_ : 1 ≤ j), (ad k L h).eigenspace (j : k) := by
    simpa only [Int.lt_iff_add_one_le, zero_add] using hu
  have hmono : Antitone F := fun a b hab ↦ iSup₂_le fun m hm ↦
    le_iSup₂_of_le (f := fun (m : ℤ) (_ : a ≤ m) ↦ (toEnd k L V h).eigenspace (m : k)) m
      (hab.trans hm) le_rfl
  have hex : ⨆ a, F a = ⊤ := top_le_iff.mp (hh ▸ iSup_mono fun m ↦
    le_iSup₂_of_le (f := fun (i : ℤ) (_ : m ≤ i) ↦ (toEnd k L V h).eigenspace (i : k)) m le_rfl
      le_rfl)
  refine End.maxGenEigenspace_le_of_apply_sub_smul_mem (f := toEnd k L V (h + u)) hmono hex
    (c := fun i ↦ (i : k)) (fun i _ v hv ↦ ?_) (fun i hi ↦ ?_)
    (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr hw))
  · rw [toEnd_apply_apply, add_lie, add_sub_right_comm]
    exact add_mem (hF i hv) (add_comm 1 i ▸ lie_mem_iSup_eigenspace_toEnd_add hu' hv)
  · exact (sub_ne_zero.mpr (Int.cast_injective.ne hi.ne')).isUnit

/-- An automorphism whose inverse acts on the `Hₖ` by the coreflection `Hₖ ↦ Hₖ - CMₖᵢ • Hᵢ`
carries the simultaneous eigenspace of the eigenvalues `χ` into that of the reflected eigenvalues
`χ - χᵢ • CM.col i`. -/
theorem _root_.LieEquiv.apply_mem_iInf_eigenspace_of_symm_apply (τ : L ≃ₗ⁅R⁆ L)
    {CM : Matrix B B R} {i : B} (hτ : ∀ k, τ.symm (H k) = H k - CM k i • H i) {χ : B → R}
    {x : L} (hx : x ∈ ⨅ k, (ad R L (H k)).eigenspace (χ k)) :
    τ x ∈ ⨅ k, (ad R L (H k)).eigenspace ((χ - χ i • CM.col i) k) := by
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, ad_apply] at hx ⊢
  intro k
  calc ⁅H k, τ x⁆ = τ ⁅τ.symm (H k), x⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    _ = ((χ - χ i • CM.col i) k) • τ x := by
      rw [hτ, sub_lie, smul_lie, hx k, hx i, smul_smul, ← sub_smul, map_smul]
      simp [Matrix.col_apply, mul_comm]

end AdjointFamily

section CommRing

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  {H : LieSubalgebra R L} {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M]
  [LieModule R L M]

variable [LieRing.IsNilpotent ↥H] in
/-- An eigenvector for the whole subalgebra `H` lies in the generalized weight space of its
eigenvalue: an honest simultaneous eigenvector is a generalized one, at nilpotency index one. -/
theorem mem_genWeightSpace_of_forall_lie_eq_smul {chi : H → R} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = chi x • v) : v ∈ genWeightSpace M chi :=
  weightSpace_le_genWeightSpace (M := M) chi <| (mem_weightSpace chi v).mpr fun x => by
    rw [LieSubalgebra.coe_bracket_of_module]
    exact hv x

/-- **The eigenvalue of a nonzero simultaneous eigenvector of a nilpotent Lie algebra is a weight**:
its generalized weight space contains that vector. -/
theorem genWeightSpace_ne_bot_of_forall_lie_eq_smul [LieRing.IsNilpotent L] {chi : L → R} {v : M}
    (hv : v ≠ 0) (h : ∀ x : L, ⁅x, v⁆ = chi x • v) : genWeightSpace M chi ≠ ⊥ := fun hbot => by
  have hmem := weightSpace_le_genWeightSpace M chi ((mem_weightSpace chi v).mpr h)
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact hv hmem

/-- **A vector supported on the coordinates of weight `chi` lies in the weight space of `chi`.**
Let `φ i` be a jointly injective family of linear maps, each scaled by precomposition with the
action through a function `w i`, such as the coordinates for a basis of weight vectors. If `φ i v`
vanishes for every `i` with `w i ≠ chi`, then `v` lies in the weight space of `chi`. -/
theorem mem_weightSpace_of_forall_apply_eq_zero {ι : Type*} {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] {φ : ∀ i, M →ₗ[R] N i} {w : ι → L → R}
    (hφ : ∀ i x m, φ i ⁅x, m⁆ = w i x • φ i m) (hinj : ∀ m, (∀ i, φ i m = 0) → m = 0)
    {chi : L → R} {v : M} (hv : ∀ i, w i ≠ chi → φ i v = 0) : v ∈ weightSpace M chi := by
  refine (mem_weightSpace chi v).mpr fun x => sub_eq_zero.mp (hinj _ fun i => ?_)
  rw [map_sub, hφ, map_smul, ← sub_smul]
  by_cases hi : w i = chi
  · rw [hi, sub_self, zero_smul]
  · rw [hv i hi, smul_zero]

/-- **Applying an adjoint eigenvector shifts the weight.** If `H` acts on `f` through `psi` under
the adjoint action and `v` lies in the weight space of `chi`, then `⁅f, v⁆` lies in the weight space
of `psi + chi`. -/
theorem lie_mem_weightSpace_of_mem_weightSpace {f : L} {psi : H → R}
    (hf : ∀ x : H, ⁅(x : L), f⁆ = psi x • f) {chi : H → R} {v : M}
    (hv : v ∈ weightSpace M chi) : ⁅f, v⁆ ∈ weightSpace M (psi + chi) := by
  rw [mem_weightSpace] at hv ⊢
  intro x
  have hvx := hv x
  simp only [LieSubalgebra.coe_bracket_of_module] at hvx ⊢
  rw [leibniz_lie, hf, hvx, smul_lie, lie_smul, Pi.add_apply, add_smul]

/-- **Applying an adjoint eigenvector shifts the eigenvalue.** If `x` acts on `v` by `a` and `f`
is an eigenvector of `ad x` of eigenvalue `c`, then `x` acts on `fᵏ v` by `a + k c`.

Each application of `f` costs one `c` by the Leibniz rule, and the statement is the induction on
`k` that accumulates the cost. The vector `fᵏ v` is allowed to be zero, when the statement is
vacuous. -/
theorem lie_pow_toEnd_eq_smul {x f : L} {a c : R} {v : M} (hv : ⁅x, v⁆ = a • v)
    (hf : ⁅x, f⁆ = c • f) (k : ℕ) :
    ⁅x, ((toEnd R L M f) ^ k) v⁆ = (a + k * c) • ((toEnd R L M f) ^ k) v := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
      have hstep : ∀ m : M, ((toEnd R L M f) ^ (k + 1)) m = ⁅f, ((toEnd R L M f) ^ k) m⁆ := by
        intro m
        rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
      rw [hstep, leibniz_lie, hf, ih, smul_lie, lie_smul, ← add_smul]
      congr 1
      push_cast
      ring

end CommRing

section Eigenvalue

/-- **The eigenvalue of a simultaneous eigenvector is linear.** If the elements of a submodule `𝔞`
of `L` act on a nonzero vector `w` through a function `χ : 𝔞 → R`, then `χ` is a linear
functional, provided `R` is a domain and `M` is torsion-free: both sides of additivity and
homogeneity act on `w` in the same way. For a subalgebra `H`, apply it to `H.toSubmodule`. -/
theorem exists_dual_eq_of_forall_lie_eq_smul {R : Type u} {L : Type v} [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] {𝔞 : Submodule R L} {M : Type w} [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree R M] [LieRingModule L M] [LieModule R L M] {χ : 𝔞 → R}
    {w : M} (hw0 : w ≠ 0) (hw : ∀ x : 𝔞, ⁅(x : L), w⁆ = χ x • w) :
    ∃ lam : Dual R 𝔞, ⇑lam = χ :=
  ⟨{ toFun := χ
     map_add' := fun x y ↦ smul_left_injective R hw0 <| by
       simp only [add_smul, ← hw]
       exact add_lie (x : L) (y : L) w
     map_smul' := fun c x ↦ smul_left_injective R hw0 <| by
       simp only [smul_eq_mul, RingHom.id_apply, mul_smul, ← hw]
       exact smul_lie c (x : L) w }, rfl⟩

/-- **Finitely many eigenvalues in a finite-dimensional subspace.** Only finitely many eigenvalues
occur among the nonzero simultaneous eigenvectors of a subalgebra `H` lying in a finite-dimensional
subspace `V`: the simultaneous eigenspaces of distinct eigenvalues are independent, so eigenvectors
of distinct eigenvalues are linearly independent. -/
theorem finite_setOf_exists_mem_lie_eq_smul {K : Type u} {L : Type v} [Field K] [LieRing L]
    [LieAlgebra K L] {H : LieSubalgebra K L} {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] (V : Submodule K M) [FiniteDimensional K V] :
    {χ : H → K | ∃ w ∈ V, w ≠ 0 ∧ ∀ x : H, ⁅(x : L), w⁆ = χ x • w}.Finite := by
  set F := {χ : H → K | ∃ w ∈ V, w ≠ 0 ∧ ∀ x : H, ⁅(x : L), w⁆ = χ x • w}
  choose w hwV hw0 hw using fun χ : F ↦ χ.property
  have hindep : iSupIndep fun χ : H → K ↦ ⨅ x : H, (toEnd K L M (x : L)).eigenspace (χ x) :=
    iSupIndep.iInf (fun x : H ↦ (toEnd K L M (x : L)).eigenspace) fun x ↦
      (toEnd K L M (x : L)).eigenspaces_iSupIndep
  have hli : LinearIndependent K w :=
    (hindep.comp Subtype.val_injective).linearIndependent _
      (fun χ ↦ Submodule.mem_iInf _ |>.mpr fun x ↦ Module.End.mem_eigenspace_iff.mpr (hw χ x)) hw0
  have : Finite F :=
    (LinearIndependent.of_comp V.subtype (v := fun χ : F ↦ (⟨w χ, hwV χ⟩ : V)) hli).finite
  exact Set.toFinite F

end Eigenvalue

section DualEigenvector

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing.IsNilpotent L] {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M]
  [LieModule R L M] {N : Type*} [AddCommGroup N] [Module R N]

/-- **A linear map on which an element acts by a scalar vanishes on the generalized weight spaces
whose weight differs from that scalar by a regular element.** If `φ ⁅x, m⁆ = c • φ m` for every `m`,
and `v` lies in the generalized weight space of `chi`, then `φ v` is killed by a power of
`c - chi x`; so `φ v = 0` as soon as `c - chi x` is regular on the codomain. It is not enough that
`c - chi x` is nonzero.

The main case is a linear functional: the hypothesis says that precomposition with the action of `x`
scales `φ` by `c`, that is, `⁅x, φ⁆ = -c • φ` for the contragredient action
`⁅x, φ⁆ = -(φ ∘ ⁅x, ·⁆)`; if `φ` is nonzero, it is an eigenvector of eigenvalue `-c`. For a
coordinate functional, the theorem says that a coordinate of a generalized weight vector vanishes if
the weight of the coordinate differs from `chi` by a regular scalar at some `x`. -/
theorem apply_eq_zero_of_mem_genWeightSpace {chi : L → R} {v : M} (hv : v ∈ genWeightSpace M chi)
    (x : L) (φ : M →ₗ[R] N) {c : R} (hφ : ∀ m, φ ⁅x, m⁆ = c • φ m)
    (hreg : IsSMulRegular N (c - chi x)) : φ v = 0 := by
  obtain ⟨k, hk⟩ := (mem_genWeightSpace M chi v).mp hv x
  have h : ((c - chi x) • (1 : Module.End R N)) ∘ₗ φ = φ ∘ₗ (toEnd R L M x - chi x • 1) := by
    ext m
    simp [hφ, sub_smul]
  refine (hreg.pow k).right_eq_zero_of_smul ?_
  simpa [smul_pow, hk] using LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h k) v

/-- **A linear map on which an element acts by a scalar reads off a generalized weight.** If
`φ ⁅x, m⁆ = c • φ m` for every `m`, with `φ` taking values in a torsion-free module over a ring
without zero divisors, and `φ` does not vanish on a vector `v` of the generalized weight space of
`chi`, then `chi x = c`. This is the contrapositive of
`TauCeti.apply_eq_zero_of_mem_genWeightSpace`: if `chi x ≠ c`, then `c - chi x` is regular on the
codomain, so `φ v = 0`. -/
theorem apply_eq_of_mem_genWeightSpace [NoZeroDivisors R] [Module.IsTorsionFree R N]
    {chi : L → R} {v : M} (hv : v ∈ genWeightSpace M chi) (x : L) (φ : M →ₗ[R] N) {c : R}
    (hφ : ∀ m, φ ⁅x, m⁆ = c • φ m) (hv0 : φ v ≠ 0) : chi x = c := by
  by_contra hne
  exact hv0 (apply_eq_zero_of_mem_genWeightSpace hv x φ hφ
    (IsSMulRegular.of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))))

end DualEigenvector

section PositiveDegree

-- `Module.End R M` is a Lie algebra under the commutator, which grades it below.
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L] {M : Type w}
  [AddCommGroup M] [Module R M] [HasUniqueDiv M] [IsNoetherian R M] [LieRingModule L M]
  [LieModule R L M]

/-- **Elements of positive degree act nilpotently.** Let `h : L` act on a Noetherian module `M`
that is torsion-free as an abelian group, for instance a finite-dimensional vector space in
characteristic zero. Then every sum `x` of eigenvectors of `ad h` with positive integer eigenvalues
acts nilpotently on `M`.

The proof grades `Module.End R M` by the integer eigenspaces of the commutator with the action of
`h`. The action of `x` lies in the positive degrees, the commutator is a derivation of the
composition, and only finitely many degrees occur, so a high enough power of `x` vanishes. In
particular `h` itself need not act with integer eigenvalues. -/
theorem isNilpotent_toEnd_of_mem_iSup_eigenspace_ad {h x : L}
    (hx : x ∈ ⨆ (j : ℤ) (_ : 0 < j), (ad R L h).eigenspace (j : R)) :
    IsNilpotent (toEnd R L M x) := by
  set D := ad R (Module.End R M) (toEnd R L M h)
  refine Submodule.isNilpotent_of_mem_iSup_pos (E := fun j : ℤ ↦ D.eigenspace (j : R))
    (fun a b ↦ by simpa only [Int.cast_add] using eigenspace_ad_mul_le _ (a : R) b)
    (Module.End.finite_ne_bot_eigenspace_intCast D) ?_
  -- the action of `x` has positive degree, since the action is a morphism of Lie algebras
  refine (iSup₂_le fun k hk y hy ↦ ?_ : _ ≤ (⨆ (k : ℤ) (_ : 0 < k), D.eigenspace (k : R)).comap
    (toEnd R L M : L →ₗ[R] Module.End R M)) hx
  refine le_iSup₂_of_le (f := fun (k : ℤ) (_ : 0 < k) ↦ D.eigenspace (k : R)) k hk le_rfl ?_
  rw [Module.End.mem_eigenspace_iff, ad_apply] at hy ⊢
  simp [← LieHom.map_lie, hy]

end PositiveDegree

section Killing

variable {K : Type u} {L : Type v} [Field K] [PerfectField K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M]
  [LieModule K L M]

/-- **Lowering by a root vector shifts the weight.** If `H` acts on `v` through the linear form
`chi` and `f` lies in the root space of `psi`, then `H` acts on `fᵏ v` through `chi + k psi`. -/
theorem lie_pow_toEnd_eq_smul_of_mem_rootSpace {chi psi : H → K} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = chi x • v) {f : L} (hf : f ∈ rootSpace H psi) (k : ℕ) (x : H) :
    ⁅(x : L), ((toEnd K L M f) ^ k) v⁆ = (chi x + k * psi x) • ((toEnd K L M f) ^ k) v := by
  refine lie_pow_toEnd_eq_smul (hv x) ?_ k
  rw [← LieSubalgebra.coe_bracket_of_module]
  exact IsKilling.lie_eq_smul_of_mem_rootSpace hf x

end Killing

end TauCeti
