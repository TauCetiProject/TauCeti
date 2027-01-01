/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Family
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.TrivSqZeroExt.Basic
import TauCeti.LinearAlgebra.Prod.Pi
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The cotangent space of a group with an open cell

Let `π : T → G` and `x i : K i → G` be homomorphisms of affine group schemes over `R`, for a finite
family of indices `i`. For lists `l₁` and `l₂` of indices consider the product map
`(t, a) ↦ ∏ x i (a i) · π t · ∏ x i (a i)`, where the first product is over `l₁` and the second over
`l₂`. Suppose that for every commutative `R`-algebra `B` each element of the kernel of
`G(B[ε]) → G(B)` is in exactly one way a product of elements of the kernels for `T` and the `K i`.
Then restriction identifies the cotangent space of `G` at the identity with the product of those of
`T` and the `K i`.

The condition holds if the product map is an open immersion, as for the big cell of a split
reductive group. There each root occurs in one of the lists, and only once. In general an index may
occur several times: the condition then implies that the number of times acts invertibly on tangent
vectors of `K i`.

## Main definitions

* `BialgHom.productPoint`: the product map on points.

## Main results

* `Derivation.productPoint_dualNumberPoint`: the product map on the points `1 + ε d`.
* `BialgHom.bijective_cotangentSpaceFamilyMap_of_productPoint`: under this condition the
  cotangent space of `G` is the product, for a finite family.
* `Derivation.range_dualCotangentMap_sup_eq_top`: if every point of `G` over `R[ε]` that reduces to
  the identity is a product of points of groups `G₁` and `G₂` over `G`, then the images of `Lie G₁`
  and `Lie G₂` span `Lie G`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, 4.1.2, for the big cell.
-/

public section

open TauCeti TauCeti.Bialgebra Derivation DualNumber TrivSqZeroExt WithConv

namespace BialgHom

section ProductPoint

variable {R H L ι : Type*} {K : ι → Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring L] [Bialgebra R L] [∀ i, Semiring (K i)] [∀ i, Bialgebra R (K i)]
  (π : H →ₐc[R] L) (x : ∀ i, H →ₐc[R] K i) (l₁ l₂ : List ι)
  {A B : Type*} [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]

/-- The product `∏ x i (a i) · π t · ∏ x i (a i)` of points, over lists `l₁` and `l₂`. -/
noncomputable def productPoint (t : WithConv (L →ₐ[R] A)) (a : ∀ i, WithConv (K i →ₐ[R] A)) :
    WithConv (H →ₐ[R] A) :=
  (l₁.map fun i ↦ (x i).mapDomain (a i)).prod * π.mapDomain t *
    (l₂.map fun i ↦ (x i).mapDomain (a i)).prod

/-- The product point is the product of the points `x i (a i)` for `i` in `l₁`, the point `π t`, and
the points `x i (a i)` for `i` in `l₂`, in this order. -/
theorem productPoint_def (t : WithConv (L →ₐ[R] A)) (a : ∀ i, WithConv (K i →ₐ[R] A)) :
    productPoint π x l₁ l₂ t a = (l₁.map fun i ↦ (x i).mapDomain (a i)).prod * π.mapDomain t *
      (l₂.map fun i ↦ (x i).mapDomain (a i)).prod :=
  (rfl)

/-- If `t` and all `a i` are the identity, then so is their product, for any lists `l₁` and `l₂`. -/
@[simp]
theorem productPoint_one :
    productPoint π x l₁ l₂ (1 : WithConv (L →ₐ[R] A)) (fun _ ↦ 1) = 1 := by
  simp only [productPoint, map_one, List.map_const', List.prod_replicate, one_pow, mul_one]

/-- The product map is natural in the algebra of values. -/
theorem mapValue_productPoint (f : A →ₐ[R] B) (t : WithConv (L →ₐ[R] A))
    (a : ∀ i, WithConv (K i →ₐ[R] A)) :
    AlgHom.mapValue f (productPoint π x l₁ l₂ t a) =
      productPoint π x l₁ l₂ (AlgHom.mapValue f t) fun i ↦ AlgHom.mapValue f (a i) := by
  simp only [productPoint, map_mul, map_list_prod, List.map_map, Function.comp_def,
    BialgHom.mapDomain_mapValue_apply]

end ProductPoint

universe uR uH uL uι uK

variable {R : Type uR} {H : Type uH} {L : Type uL} {ι : Type uι} {K : ι → Type uK} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [CommRing L] [HopfAlgebra R L] [∀ i, CommRing (K i)]
  [∀ i, HopfAlgebra R (K i)] {π : H →ₐc[R] L} {x : ∀ i, H →ₐc[R] K i} {l₁ l₂ : List ι}

/-- **The product map on dual-number points**: the product of the points `1 + ε d` and
`1 + ε (e i)` is `1 + ε χ`, where `χ` is the image of `d` plus the images of the `e i`, one for
each occurrence of `i` in `l₁` and in `l₂`. -/
theorem _root_.Derivation.productPoint_dualNumberPoint {B : Type*} [CommRing B] [Algebra R B]
    (d : Derivation R L (CounitAlgebra R L B))
    (e : ∀ i, Derivation R (K i) (CounitAlgebra R (K i) B)) :
    productPoint π x l₁ l₂ d.dualNumberPoint (fun i ↦ (e i).dualNumberPoint) =
      ((l₁.map fun i ↦ derivationComp (x i) (e i)).sum + derivationComp π d +
        (l₂.map fun i ↦ derivationComp (x i) (e i)).sum).dualNumberPoint := by
  simp only [productPoint_def, mapDomain_dualNumberPoint, dualNumberPoint_add,
    List.dualNumberPoint_sum, List.map_map, Function.comp_def]

/-- `productPoint_dualNumberPoint` for tangent vectors given by linear maps on the cotangent spaces,
with the terms collected by index. -/
private theorem productPoint_dualNumberPoint_cotangentLinearEquiv [Fintype ι] [DecidableEq ι]
    {B : Type*} [CommRing B] [Algebra R B] (φ : CotangentSpace R L →ₗ[R] B)
    (ψ : ∀ i, CotangentSpace R (K i) →ₗ[R] B) :
    productPoint π x l₁ l₂ (cotangentLinearEquiv φ).dualNumberPoint
        (fun i ↦ (cotangentLinearEquiv (ψ i)).dualNumberPoint) =
      (cotangentLinearEquiv (φ ∘ₗ cotangentSpaceMap π +
        ∑ i, (l₁ ++ l₂).count i • ψ i ∘ₗ cotangentSpaceMap (x i))).dualNumberPoint := by
  have hsum := Multiset.finsum_count_nsmul_eq_sum_map (l₁ ++ l₂ : List ι)
    fun i ↦ ψ i ∘ₗ cotangentSpaceMap (x i)
  rw [finsum_eq_sum_of_fintype] at hsum
  simp only [Multiset.coe_count, Multiset.map_coe, Multiset.sum_coe] at hsum
  rw [productPoint_dualNumberPoint, add_right_comm, ← List.sum_append, ← List.map_append, add_comm,
    hsum]
  simp only [← cotangentLinearEquiv_comp_cotangentSpaceMap, map_add, map_list_sum, List.map_map,
    Function.comp_def]

/-- The assumptions of `bijective_cotangentSpaceFamilyMap_of_productPoint` for one algebra `B`, in
terms of linear maps on the cotangent spaces: each linear map from the cotangent space of `G` to `B`
is in exactly one way a sum of linear maps on those of `T` and the `K i`, composed with restriction
and taken with the multiplicities of `i` in the two lists. -/
private theorem bijective_comp_cotangentSpaceMap_of_productPoint [Fintype ι] [DecidableEq ι]
    {B : Type*} [CommRing B] [Algebra R B]
    (hex : ∀ g : WithConv (H →ₐ[R] B[ε]), AlgHom.mapValue (fstHom R B B) g = 1 →
      ∃ (t : WithConv (L →ₐ[R] B[ε])) (a : ∀ i, WithConv (K i →ₐ[R] B[ε])),
        AlgHom.mapValue (fstHom R B B) t = 1 ∧ (∀ i, AlgHom.mapValue (fstHom R B B) (a i) = 1) ∧
          productPoint π x l₁ l₂ t a = g)
    (huniq : ∀ (t : WithConv (L →ₐ[R] B[ε])) (a : ∀ i, WithConv (K i →ₐ[R] B[ε])),
      AlgHom.mapValue (fstHom R B B) t = 1 → (∀ i, AlgHom.mapValue (fstHom R B B) (a i) = 1) →
        productPoint π x l₁ l₂ t a = 1 → t = 1 ∧ ∀ i, a i = 1) :
    Function.Bijective fun p : (CotangentSpace R L →ₗ[R] B) ×
      (∀ i, CotangentSpace R (K i) →ₗ[R] B) ↦ p.1 ∘ₗ cotangentSpaceMap π +
        ∑ i, (l₁ ++ l₂).count i • p.2 i ∘ₗ cotangentSpaceMap (x i) := by
  refine ⟨fun p q hpq ↦ sub_eq_zero.1 ?_, fun χ ↦ ?_⟩
  · obtain ⟨ht, ha⟩ := huniq _ _
      (mapValue_fstHom_dualNumberPoint (cotangentLinearEquiv (p - q).1))
      (fun i ↦ mapValue_fstHom_dualNumberPoint (cotangentLinearEquiv ((p - q).2 i))) (by
        rw [productPoint_dualNumberPoint_cotangentLinearEquiv, dualNumberPoint_eq_one_iff,
          LinearEquiv.map_eq_zero_iff, ← sub_eq_zero.2 hpq]
        simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, LinearMap.sub_comp, smul_sub,
          Finset.sum_sub_distrib, add_sub_add_comm])
    simp only [dualNumberPoint_eq_one_iff, LinearEquiv.map_eq_zero_iff] at ht ha
    exact Prod.ext ht (funext ha)
  · obtain ⟨t, a, ht, ha, hg⟩ := hex _ (mapValue_fstHom_dualNumberPoint (cotangentLinearEquiv χ))
    -- Points that reduce to the identity are `1 + ε d`, and each `d` comes from a linear map.
    obtain ⟨d, rfl⟩ := mem_ker_mapValue_fstHom_iff.1 (MonoidHom.mem_ker.2 ht)
    choose e he using fun i ↦ mem_ker_mapValue_fstHom_iff.1 (MonoidHom.mem_ker.2 (ha i))
    obtain rfl := funext he
    obtain ⟨φ, rfl⟩ := cotangentLinearEquiv.surjective d
    obtain ⟨ψ, rfl⟩ := Function.Surjective.piMap (fun _ ↦ cotangentLinearEquiv.surjective) e
    simp only [Pi.map_apply] at hg
    rw [productPoint_dualNumberPoint_cotangentLinearEquiv] at hg
    exact ⟨(φ, ψ), cotangentLinearEquiv.injective (dualNumberPoint_injective hg)⟩

/-- **The cotangent space of a group with an open cell.** Let the family of the `K i` be
finite, and fix lists `l₁` and `l₂` of indices. Suppose that, for every commutative `R`-algebra `B`,
each point of `G` over `B[ε]` that reduces to the identity over `B` is `productPoint π x l₁ l₂ t a`
for such points `t` of `T` and `a i` of the `K i`, and that such a product is the identity only if
`t` and all `a i` are. Then restriction identifies the cotangent space of `G` at the identity with
the product of those of `T` and the `K i`. -/
theorem bijective_cotangentSpaceFamilyMap_of_productPoint [Finite ι]
    (hex : ∀ (B : Type max uR uH uL uι uK) [CommRing B] [Algebra R B]
      (g : WithConv (H →ₐ[R] B[ε])), AlgHom.mapValue (fstHom R B B) g = 1 →
      ∃ (t : WithConv (L →ₐ[R] B[ε])) (a : ∀ i, WithConv (K i →ₐ[R] B[ε])),
        AlgHom.mapValue (fstHom R B B) t = 1 ∧ (∀ i, AlgHom.mapValue (fstHom R B B) (a i) = 1) ∧
          productPoint π x l₁ l₂ t a = g)
    (huniq : ∀ (B : Type max uR uH uL uι uK) [CommRing B] [Algebra R B]
      (t : WithConv (L →ₐ[R] B[ε])) (a : ∀ i, WithConv (K i →ₐ[R] B[ε])),
      AlgHom.mapValue (fstHom R B B) t = 1 → (∀ i, AlgHom.mapValue (fstHom R B B) (a i) = 1) →
        productPoint π x l₁ l₂ t a = 1 → t = 1 ∧ ∀ i, a i = 1) :
    Function.Bijective (cotangentSpaceFamilyMap π x) := by
  classical
  have := Fintype.ofFinite ι
  -- An algebra that contains the cotangent space of `G` and the cokernel of restriction.
  let N := LinearMap.range (cotangentSpaceFamilyMap π x)
  let B := SymmetricAlgebra R (CotangentSpace R H × (_ ⧸ N))
  let e₁ : _ →ₗ[R] B := SymmetricAlgebra.ι R _ ∘ₗ LinearMap.inl R _ _
  let e₂ : _ →ₗ[R] B := SymmetricAlgebra.ι R _ ∘ₗ LinearMap.inr R _ _
  have he₁ : Function.Injective e₁ :=
    (SymmetricAlgebra.ι_injective R _).comp LinearMap.inl_injective
  have he₂ : Function.Injective e₂ :=
    (SymmetricAlgebra.ι_injective R _).comp LinearMap.inr_injective
  have hS := bijective_comp_cotangentSpaceMap_of_productPoint (hex B) (huniq B)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v hv ↦ (map_eq_zero_iff e₁ he₁).1 ?_
    obtain ⟨p, hp⟩ := hS.surjective e₁
    simp only [cotangentSpaceFamilyMap_apply, Prod.mk_eq_zero, funext_iff, Pi.zero_apply] at hv
    simp [← hp, hv.1, hv.2]
  · refine LinearMap.range_eq_top.1 (LinearMap.range_eq_top_of_cancel fun u v huv ↦ ?_)
    refine (LinearMap.cancel_left he₂).1
      (LinearMap.injective_comp_prod_pi_of_injective _ hS.injective ?_)
    simp only [← cotangentSpaceFamilyMap_def, LinearMap.comp_assoc, huv]

end BialgHom

/-- A point over `R`, regarded as a constant point over `R[ε]`, reduces to itself. -/
private theorem rightInverse_mapValue_inlAlgHom {R H : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] : Function.RightInverse
      (AlgHom.mapValue (H := H) (inlAlgHom R R R)) (AlgHom.mapValue (fstHom R R R)) := fun x ↦ by
  rw [AlgHom.mapValue_mapValue, fstHom_comp_inlAlgHom, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- **Spanning the Lie algebra by two subgroups.** Let `G₁ → G` and `G₂ → G` be homomorphisms of
affine group schemes over `R`. Suppose that every point of `G` over the dual numbers `R[ε]` that
reduces to the identity over `R` is the product of a point of `G₁` and a point of `G₂`. Then `Lie G`
is the sum of the images of `Lie G₁` and `Lie G₂`. The factors need not reduce to the identity, and
they need not be unique. -/
theorem Derivation.range_dualCotangentMap_sup_eq_top {R H K L : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [CommRing K] [HopfAlgebra R K] [CommRing L] [HopfAlgebra R L]
    {φ : H →ₐc[R] K} {ψ : H →ₐc[R] L}
    (h : ∀ g : WithConv (H →ₐ[R] R[ε]), AlgHom.mapValue (fstHom R R R) g = 1 →
      ∃ (p : WithConv (K →ₐ[R] R[ε])) (q : WithConv (L →ₐ[R] R[ε])),
        φ.mapDomain p * ψ.mapDomain q = g) :
    LinearMap.range (dualCotangentMap φ) ⊔ LinearMap.range (dualCotangentMap ψ) = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  have hv := mapValue_fstHom_dualNumberPoint (cotangentLinearEquiv v)
  obtain ⟨p, q, hg⟩ := h _ hv
  -- Divide both factors by the constant points with the same reductions.
  obtain ⟨d, hd⟩ := mem_ker_mapValue_fstHom_iff.1
    (MonoidHom.mul_inv_section_mem_ker _ rightInverse_mapValue_inlAlgHom p)
  obtain ⟨e, he⟩ := mem_ker_mapValue_fstHom_iff.1 ((MonoidHom.normal_ker _).mem_comm
    (MonoidHom.mul_inv_section_mem_ker _ rightInverse_mapValue_inlAlgHom q))
  -- These constant points cancel, because the product of the reductions is the identity.
  have h₁ := congrArg (AlgHom.mapValue (inlAlgHom R R R)) (hg ▸ hv)
  rw [map_mul, map_mul, map_one, ← BialgHom.mapDomain_mapValue_apply,
    ← BialgHom.mapDomain_mapValue_apply, ← BialgHom.mapDomain_mapValue_apply,
    ← BialgHom.mapDomain_mapValue_apply] at h₁
  have hde : φ.mapDomain d.dualNumberPoint * ψ.mapDomain e.dualNumberPoint =
      (cotangentLinearEquiv v).dualNumberPoint := by
    have hcancel {Γ : Type _} [Group Γ] {a b c d : Γ} (h : b * c = 1) :
        a * b⁻¹ * (c⁻¹ * d) = a * d := by
      rw [inv_eq_of_mul_eq_one_right h, mul_assoc, mul_inv_cancel_left]
    simpa only [hd, he, ← hg, map_mul, map_inv] using hcancel h₁
  rw [mapDomain_dualNumberPoint, mapDomain_dualNumberPoint, ← dualNumberPoint_add] at hde
  rw [← cotangentLinearEquiv.symm_apply_apply v, ← dualNumberPoint_injective hde, map_add,
    ← dualCotangentMap_cotangentLinearEquiv_symm, ← dualCotangentMap_cotangentLinearEquiv_symm]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
