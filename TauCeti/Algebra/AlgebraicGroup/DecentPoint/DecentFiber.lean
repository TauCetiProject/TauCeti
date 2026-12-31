/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Slopes
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic
public import TauCeti.Algebra.Module.Lattice.StandardLattice
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Tensor
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.LinearAlgebra.Basis.FixedBySemilinear
import TauCeti.LinearAlgebra.Basis.Span.Extend
import TauCeti.LinearAlgebra.TensorProduct.SMulDistribClass

/-!
# The decent fibre of the isocrystal of a decent point

Let `σ` be an automorphism of a field `L` over a commutative ring `E`, let `G = Spec H` be an
affine group over `E`, and let `b ∈ G(L)` be decent of period `r` for a unit `π` of `L`, with
cocharacter `l`: the product `b σ(b) ⋯ σ^(r-1)(b)` is `l(π)` (`TauCeti.IsDecentPoint`). For a
representation `V` of `G`, the space `L ⊗[E] V` carries the `σ`-semilinear map `b σ`
(`TauCeti.Comodule.semilinearEndOfPoint`); in the motivating case, where `L` is the completed
maximal unramified extension of a `p`-adic field and `σ` its Frobenius, this is the isocrystal of
`V` attached to `b`.

Let `K` be a ring mapping to the elements of `L` fixed by `σ ^ r`, for instance the unramified
extension `ℚ_{p^r}` inside the completion of `ℚ_p^{ur}`. This file identifies the decent fibre
`ω_r(L ⊗ V)` (`LinearMap.decentFiber`), the `K`-span of the vectors `x` with
`(b σ) ^ r x = π ^ c • x`, with the `K`-structure `K ⊗[E] V` of `L ⊗[E] V`.

* Every vector `1 ⊗ v` lies in the decent fibre. Indeed `1 ⊗ v` is the sum of its components of
  the weights `n` of `l`, which are fixed by `σ ^ r` because `σ ^ r` fixes `l`, and on such a
  component `(b σ) ^ r` is multiplication by `π ^ n`.
* Conversely, suppose that `σ` preserves a valuation `v` with `v π ≠ 1` and that every element of
  `L` fixed by `σ ^ r` comes from `K`. A decent basis of `L ⊗ V` can be chosen among the weight
  vectors fixed by `σ ^ r` (`TauCeti.IsDecentPoint.exists_basis_iterate_eq`), and it is a
  `K`-basis of the decent fibre (`LinearMap.decentFiber_eq_span_range`). In any basis of `L ⊗ V`
  made of vectors fixed by `σ ^ r`, such as a basis chosen among the vectors `1 ⊗ v` or, if `V`
  has a basis `e`, the basis `1 ⊗ e i`, the coordinates of a vector fixed by `σ ^ r` are fixed by
  `σ ^ r`, so they come from `K`.

So the decent fibre is the `K`-span of the vectors `1 ⊗ v`, the standard lattice
`TauCeti.standardLattice E K L V`. If moreover `K → L` is injective, then for a basis `e` of `V`
the vectors `1 ⊗ e i` form a `K`-basis of the decent fibre. If in addition `K` is an `E`-algebra
and `V` is flat, the map `k ⊗ v ↦ k ⊗ v` is an isomorphism `K ⊗[E] V ≃ ω_r(L ⊗ V)`
(`TauCeti.isBaseChange_toStandardLattice`), natural in `V` and compatible with tensor products and
with the unit object. In the motivating
case this is the identification `ω_r(L ⊗ V) = ℚ_{p^r} ⊗ V` of the decent fibre functor of Chen with
scalar extension, through which the tensor automorphisms of `ω_r` on the isocrystals of the
representations of `G` become points of `G` over `ℚ_{p^r}`-algebras.

## Main results

* `TauCeti.IsDecentPoint.one_tmul_mem_decentFiber`: the vectors `1 ⊗ v` are decent.
* `TauCeti.IsDecentPoint.isBaseChange_decentFiber_subtype`: scalar extension of the decent fibre
  from `K` to `L` recovers `L ⊗ V`.
* `TauCeti.IsDecentPoint.decentFiber_eq_span_range_baseChange`: for a basis `e` of `V`, the decent
  fibre is the `K`-span of the vectors `1 ⊗ e i`.
* `TauCeti.IsDecentPoint.decentFiber_eq_standardLattice`: the decent fibre is the standard
  lattice, the `K`-span of the vectors `1 ⊗ v`.
* `TauCeti.IsDecentPoint.decentFiberBasis`: for a basis `e` of `V` and `K → L` injective, the
  `K`-basis `1 ⊗ e i` of the decent fibre.
* `TauCeti.IsDecentPoint.finrank_decentFiber`: for `K → L` injective, the decent fibre has
  `K`-dimension `dim_E V`.
* `TauCeti.IsDecentPoint.decentFiberEquiv`: for `V` flat and `K → L` injective, the decent
  identification `K ⊗[E] V ≃ ω_r(L ⊗ V)`; `TauCeti.IsDecentPoint.coe_decentFiberEquiv_tmul` and
  `TauCeti.IsDecentPoint.decentFiberEquiv_symm_one_tmul` compute it and its inverse.
* `TauCeti.IsDecentPoint.decentFiberMap_decentFiberEquiv`: it is natural in `V`.
* `TauCeti.IsDecentPoint.decentFiberMap_decentFiberTensorMap`: it is compatible with the tensor
  comparison maps of the decent fibre and of scalar extension.
* `TauCeti.IsDecentPoint.decentFiberMap_decentFiberEquiv_trivial`: it is compatible with the unit
  comparison map `K → ω_r(L)` of the decent fibre.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.1 and §3.3.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, §5.1.
-/

public section

open Module TensorProduct WithConv TauCeti.Cocharacter

namespace TauCeti.IsDecentPoint

section CommSemiring

variable {E L H V : Type*} [CommSemiring E] [Field L] [Algebra E L] [Semiring H] [Bialgebra E H]
  [AddCommMonoid V] [Module E V] [Comodule E H V]
  {σ : L ≃ₐ[E] L} {π : Lˣ} {b : WithConv (H →ₐ[E] L)} {r : ℕ}
  {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
  {K : Type*} [CommRing K] [Algebra K L]

/-- **The vectors `1 ⊗ v` are decent.** For a decent point `b` of period `r`, every vector `1 ⊗ v`
of `L ⊗ V` lies in the decent fibre of `b σ` of period `r`. -/
theorem one_tmul_mem_decentFiber (h : IsDecentPoint σ π b r l) (x : V) :
    (1 : L) ⊗ₜ[E] x ∈
      (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).decentFiber K (π : L) r := by
  let _ := Comodule.baseChange (R := E) (H := H) (M := V) L
  -- Split `1 ⊗ x` into its weight components for `l`; each is fixed by `σ ^ r`.
  obtain ⟨t, ht⟩ := (l.eventually_sum_cocharacterWeightProj ((1 : L) ⊗ₜ[E] x)).exists
  rw [← ht]
  refine Submodule.sum_mem _ fun n _ ↦ LinearMap.mem_decentFiber_of_iterate_eq (c := n) ?_
  rw [Comodule.coe_semilinearEndOfPoint_eq_smul]
  exact h.iterate_eq_zpow_smul (l.cocharacterWeightProj_mem n _)
    (h.pow_smul_cocharacterWeightProj_one_tmul n x)

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- For a decent point `b` of period `r`, under the hypotheses of
`LinearMap.decentFiber_eq_span_range`, the space `L ⊗ V` has a basis of vectors fixed by `σ ^ r`
whose `K`-span is the decent fibre of `b σ`. -/
private theorem exists_basis_decentFiber_eq_span_range (h : IsDecentPoint σ π b r l)
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1)
    (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) :
    ∃ f : Basis (Module.Free.ChooseBasisIndex L (L ⊗[E] V)) L (L ⊗[E] V),
      (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).decentFiber K (π : L) r =
        Submodule.span K (Set.range f) ∧ ∀ i, (σ ^ r) • f i = f i := by
  obtain ⟨f, a, hf⟩ := h.exists_basis_iterate_eq (Module.Free.chooseBasis L (L ⊗[E] V))
  refine ⟨f, LinearMap.decentFiber_eq_span_range (a := a) (fun x ↦ hv x) π.ne_zero hvπ
    (fun x hx ↦ hK x (by rwa [AlgEquiv.coe_pow])) fun i ↦ ?_, fun i ↦ (hf i).2.2⟩
  rw [Comodule.coe_semilinearEndOfPoint_eq_smul]
  exact (hf i).2.1

/-- For a decent point `b` of period `r`, under the hypotheses of
`LinearMap.decentFiber_eq_span_range`, the decent fibre of `b σ` lies in the `K`-span of every
basis of `L ⊗ V` made of vectors fixed by `σ ^ r`. -/
private theorem decentFiber_le_span_range (h : IsDecentPoint σ π b r l)
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1)
    (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) {ι : Type*}
    (B : Basis ι L (L ⊗[E] V)) (hB : ∀ i, (σ ^ r) • B i = B i) :
    (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).decentFiber K (π : L) r ≤
      Submodule.span K (Set.range B) := by
  -- The decent fibre is spanned by a decent basis `f` of vectors fixed by `σ ^ r`, whose
  -- coordinates in `B` are therefore fixed by `σ ^ r`.
  obtain ⟨f, hspan, hf⟩ := h.exists_basis_decentFiber_eq_span_range (V := V) hv hvπ hK
  rw [hspan]
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦
    (B.mem_span_range_iff_forall_repr_mem _).2 fun j ↦ hK _ ?_)
  have hfix := Filter.eventually_top.1 (B.eventually_forall_apply_repr_eq (G := Unit) (F := ⊤)
    (σ := fun _ ↦ TauCeti.DistribMulAction.toSemilinearMap L (L ⊗[E] V) (σ ^ r))
    (fun i ↦ .of_forall fun _ ↦ (TauCeti.DistribMulAction.toSemilinearMap_apply ..).trans (hB i))
    (.of_forall fun _ ↦ (TauCeti.DistribMulAction.toSemilinearMap_apply ..).trans (hf i))) () j
  rwa [MulSemiringAction.toRingHom_apply, AlgEquiv.smul_def] at hfix

/-- **Scalar extension of the decent fibre of a decent point.** Let `b` be decent of period `r`.
If `σ` preserves a valuation `v` with `v π ≠ 1` and every element of `L` fixed by `σ ^ r` comes
from `K`, the inclusion of the decent fibre of `b σ` into `L ⊗ V` is a base change from `K` to
`L`. -/
theorem isBaseChange_decentFiber_subtype (h : IsDecentPoint σ π b r l)
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1)
    (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) :
    IsBaseChange L
      ((Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).decentFiber K (π : L) r).subtype := by
  obtain ⟨f, hspan, -⟩ := h.exists_basis_decentFiber_eq_span_range (V := V) hv hvπ hK
  rw [hspan]
  exact f.isBaseChange_span

/-- **The decent fibre of a decent point, in a basis.** Let `b` be decent of period `r`, and let
`e` be a basis of `V`. If `σ` preserves a valuation `v` with `v π ≠ 1` and every element of `L`
fixed by `σ ^ r` comes from `K`, the decent fibre of `b σ` of period `r` is the `K`-span of the
vectors `1 ⊗ e i`. -/
theorem decentFiber_eq_span_range_baseChange (h : IsDecentPoint σ π b r l)
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1)
    (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) {ι : Type*} (e : Basis ι E V) :
    (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).decentFiber K (π : L) r =
      Submodule.span K (Set.range (e.baseChange L)) := by
  refine le_antisymm (h.decentFiber_le_span_range hv hvπ hK _ fun i ↦ ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)) <;> rw [Basis.baseChange_apply]
  · rw [ScalarAut.smul_tmul, map_one]
  · exact h.one_tmul_mem_decentFiber (e i)

variable [FaithfulSMul K L]

/-- **A basis of the decent fibre of a decent point.** Let `b` be decent of period `r`, and let `e`
be a basis of `V`. If `K → L` is injective, `σ` preserves a valuation `v` with `v π ≠ 1` and every
element of `L` fixed by `σ ^ r` comes from `K`, the vectors `1 ⊗ e i` form a `K`-basis of the decent
fibre of `b σ` of period `r`. -/
noncomputable def decentFiberBasis (h : IsDecentPoint σ π b r l) (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π ≠ 1) (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) {ι : Type*}
    (e : Basis ι E V) :
    Basis ι K ((Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).decentFiber K (π : L) r) :=
  (Basis.span ((e.baseChange L).linearIndependent.restrict_scalars' K)).map
    (LinearEquiv.ofEq _ _ (h.decentFiber_eq_span_range_baseChange hv hvπ hK e).symm)

/-- The members of the basis `TauCeti.IsDecentPoint.decentFiberBasis` are the vectors `1 ⊗ e i`. -/
@[simp]
theorem coe_decentFiberBasis (h : IsDecentPoint σ π b r l) (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π ≠ 1) (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) {ι : Type*}
    (e : Basis ι E V) (i : ι) :
    (h.decentFiberBasis hv hvπ hK e i : L ⊗[E] V) = (1 : L) ⊗ₜ[E] e i := by
  rw [decentFiberBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
  exact Basis.baseChange_apply ..

/-- **The dimension of the decent fibre of a decent point.** Let `b` be decent of period `r`, and
let `V` be free. If `K → L` is injective, `σ` preserves a valuation `v` with `v π ≠ 1` and every
element of `L` fixed by `σ ^ r` comes from `K`, the decent fibre of `b σ` of period `r` has
`K`-dimension `dim_E V`. -/
theorem finrank_decentFiber [Module.Free E V] (h : IsDecentPoint σ π b r l)
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1)
    (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) :
    finrank K ((Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).decentFiber K (π : L) r) =
      finrank E V := by
  have := (algebraMap K L).domain_nontrivial
  have := (algebraMap E L).domain_nontrivial
  rw [finrank_eq_nat_card_basis (h.decentFiberBasis hv hvπ hK (Module.Free.chooseBasis E V)),
    finrank_eq_nat_card_basis (Module.Free.chooseBasis E V)]

end CommSemiring

section CommRing

variable {E L H V : Type*} [CommRing E] [Field L] [Algebra E L] [Semiring H] [Bialgebra E H]
  [AddCommGroup V] [Module E V] [Comodule E H V]
  {σ : L ≃ₐ[E] L} {π : Lˣ} {b : WithConv (H →ₐ[E] L)} {r : ℕ}
  {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
  {K : Type*} [CommRing K] [Algebra K L]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- **The decent fibre of a decent point.** Let `b` be decent of period `r`. If `σ` preserves a
valuation `v` with `v π ≠ 1` and every element of `L` fixed by `σ ^ r` comes from `K`, the decent
fibre of `b σ` of period `r` is the standard lattice of `L ⊗ V` over `K`, the `K`-span of the
vectors `1 ⊗ v`. If `V` is flat, `K` is an `E`-algebra and `K → L` is injective, it is therefore
`K ⊗[E] V`; see `TauCeti.IsDecentPoint.decentFiberEquiv`. -/
theorem decentFiber_eq_standardLattice (h : IsDecentPoint σ π b r l)
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1)
    (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) :
    (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).decentFiber K (π : L) r =
      standardLattice E K L V := by
  rw [standardLattice_eq_span]
  refine le_antisymm ?_ (Submodule.span_le.2 (Set.range_subset_iff.2 h.one_tmul_mem_decentFiber))
  -- A basis of `L ⊗ V` can be chosen among the vectors `1 ⊗ v`, which are fixed by `σ ^ r`.
  have hspan : Submodule.span L (Set.range fun x : V ↦ (1 : L) ⊗ₜ[E] x) = ⊤ := by
    rw [← Set.image_univ]
    refine (Submodule.baseChange_span L (Set.univ : Set V)).symm.trans ?_
    rw [Submodule.span_univ, Submodule.baseChange_top]
  obtain ⟨B, hB⟩ := (Module.Free.chooseBasis L (L ⊗[E] V)).exists_forall_mem_of_span_eq_top hspan
  choose w hw using hB
  refine (h.decentFiber_le_span_range hv hvπ hK B fun i ↦ ?_).trans
    (Submodule.span_mono (Set.range_subset_iff.2 fun i ↦ ⟨w i, hw i⟩))
  rw [← hw i, ScalarAut.smul_tmul, map_one]

section Equiv

/-! ### The decent fibre is the scalar extension `K ⊗[E] V` -/

variable [FaithfulSMul K L] [Algebra E K] [IsScalarTower E K L]

variable [Module.Flat E V]

/-- **The decent identification.** Let `b` be decent of period `r`, let `V` be flat, and let `K`
be an `E`-algebra. If `K → L` is injective, `σ` preserves a valuation `v` with `v π ≠ 1` and every
element of `L` fixed by `σ ^ r` comes from `K`, the map `k ⊗ v ↦ k ⊗ v` identifies `K ⊗[E] V` with
the decent fibre of `b σ` on `L ⊗[E] V` of period `r`. It is the identification of `K ⊗[E] V` with
the standard lattice (`TauCeti.isBaseChange_toStandardLattice`). -/
noncomputable def decentFiberEquiv (h : IsDecentPoint σ π b r l) (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π ≠ 1) (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) :
    K ⊗[E] V ≃ₗ[K] (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).decentFiber K (π : L) r :=
  (isBaseChange_toStandardLattice (L := E) (A := K) (B := L) (D := V)).equiv ≪≫ₗ
    LinearEquiv.ofEq _ _ (h.decentFiber_eq_standardLattice hv hvπ hK).symm

/-- The decent identification sends `k ⊗ v` to `k ⊗ v`. -/
@[simp]
theorem coe_decentFiberEquiv_tmul (h : IsDecentPoint σ π b r l) (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π ≠ 1) (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) (k : K) (x : V) :
    (h.decentFiberEquiv hv hvπ hK (k ⊗ₜ[E] x) : L ⊗[E] V) = algebraMap K L k ⊗ₜ[E] x := by
  rw [decentFiberEquiv, LinearEquiv.trans_apply, IsBaseChange.equiv_tmul,
    LinearEquiv.coe_ofEq_apply, Submodule.coe_smul, coe_toStandardLattice, smul_tmul',
    Algebra.algebraMap_eq_smul_one]

/-- The inverse of the decent identification sends the decent vector `1 ⊗ v` to `1 ⊗ v`. -/
@[simp]
theorem decentFiberEquiv_symm_one_tmul (h : IsDecentPoint σ π b r l) (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π ≠ 1) (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) (x : V) :
    (h.decentFiberEquiv hv hvπ hK).symm ⟨(1 : L) ⊗ₜ[E] x, h.one_tmul_mem_decentFiber x⟩ =
      (1 : K) ⊗ₜ[E] x := by
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (by rw [coe_decentFiberEquiv_tmul, map_one])

/-- **Naturality of the decent identification.** A linear map `f : V → W` whose scalar extension
intertwines the semilinear actions of `b`, for instance a morphism of representations, induces on
decent fibres the map `id ⊗ f : K ⊗ V → K ⊗ W`. -/
theorem decentFiberMap_decentFiberEquiv {W : Type*} [AddCommGroup W] [Module E W]
    [Comodule E H W] [Module.Flat E W] (h : IsDecentPoint σ π b r l) (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π ≠ 1) (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L))
    (f : V →ₗ[E] W)
    (hf : ∀ x, f.baseChange L (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b x) =
      Comodule.semilinearEndOfPoint W (σ : L →ₐ[E] L) b (f.baseChange L x))
    (x : K ⊗[E] V) :
    LinearMap.decentFiberMap K (π : L) r (f.baseChange L) hf (h.decentFiberEquiv hv hvπ hK x) =
      h.decentFiberEquiv hv hvπ hK (f.baseChange K x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul k x =>
    apply Subtype.ext
    rw [LinearMap.coe_decentFiberMap_apply, LinearMap.baseChange_tmul, coe_decentFiberEquiv_tmul,
      coe_decentFiberEquiv_tmul, LinearMap.baseChange_tmul]

section Tensor

attribute [local instance] Comodule.tensor

/-- **Compatibility of the decent identification with tensor products.** Let `V` and `W` be flat.
The comparison map `ω_r(L ⊗ V) ⊗[K] ω_r(L ⊗ W) → ω_r((L ⊗ V) ⊗[L] (L ⊗ W))` of the decent fibre,
followed by the identification `(L ⊗ V) ⊗[L] (L ⊗ W) ≅ L ⊗ (V ⊗ W)`, which intertwines the
semilinear actions of `b`, corresponds under the decent identification to the identification
`(K ⊗ V) ⊗[K] (K ⊗ W) ≅ K ⊗ (V ⊗ W)`. -/
theorem decentFiberMap_decentFiberTensorMap {W : Type*} [AddCommGroup W] [Module E W]
    [Comodule E H W] [Module.Flat E W] (h : IsDecentPoint σ π b r l) (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π ≠ 1) (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L))
    (x : K ⊗[E] V) (y : K ⊗[E] W) :
    LinearMap.decentFiberMap K (π : L) r
        (AlgebraTensorModule.distribBaseChange E L V W).symm.toLinearMap
        (Comodule.distribBaseChange_symm_map_semilinearEndOfPoint (σ : L →ₐ[E] L) b)
        (LinearMap.decentFiberTensorMap K (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b)
          (Comodule.semilinearEndOfPoint W (σ : L →ₐ[E] L) b) (π : L) r
          (h.decentFiberEquiv hv hvπ hK x ⊗ₜ h.decentFiberEquiv hv hvπ hK y)) =
      h.decentFiberEquiv hv hvπ hK
        ((AlgebraTensorModule.distribBaseChange E K V W).symm (x ⊗ₜ y)) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, add_tmul, hx, hx']
  | tmul k m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, tmul_add, hy, hy']
    | tmul k' n =>
      apply Subtype.ext
      -- `AlgEquiv.toAlgHom_toRingHom` would rewrite `σ` inside the type of the decent fibre.
      simp [-AlgEquiv.toAlgHom_toRingHom]

end Tensor

section Unit

attribute [local instance] Comodule.trivial

/-- **Compatibility of the decent identification with the unit.** For the trivial representation
`E`, the identification `L ⊗[E] E ≅ L`, which intertwines the semilinear action of `b` with `σ`,
corresponds under the decent identification to the unit comparison map `K → ω_r(L)` of the decent
fibre, preceded by the identification `K ⊗[E] E ≅ K`. -/
theorem decentFiberMap_decentFiberEquiv_trivial (h : IsDecentPoint σ π b r l)
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1)
    (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L)) (x : K ⊗[E] E) :
    LinearMap.decentFiberMap K (π : L) r (AlgebraTensorModule.rid E L L).toLinearMap
        (fun y ↦ by
          rw [LinearEquiv.coe_toLinearMap, RingHom.toSemilinearMap_apply, RingHom.toFun_eq_coe]
          exact Comodule.rid_semilinearEndOfPoint_trivial (σ : L →ₐ[E] L) b y)
        (h.decentFiberEquiv hv hvπ hK x) =
      LinearMap.decentFiberUnitMap K ((σ : L →ₐ[E] L) : L →+* L) (π : L) r
        (AlgebraTensorModule.rid E K K x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul k e =>
    apply Subtype.ext
    rw [LinearMap.coe_decentFiberMap_apply, LinearEquiv.coe_toLinearMap, coe_decentFiberEquiv_tmul,
      AlgebraTensorModule.rid_tmul, AlgebraTensorModule.rid_tmul,
      LinearMap.coe_decentFiberUnitMap, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_assoc]

end Unit

end Equiv

end CommRing

end TauCeti.IsDecentPoint
