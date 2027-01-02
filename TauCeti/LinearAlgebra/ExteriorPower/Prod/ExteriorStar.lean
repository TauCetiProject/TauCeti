/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ExteriorStar
public import TauCeti.LinearAlgebra.ExteriorPower.PlaneStar
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Square

import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# The exterior operator of an orthogonal sum of two planes

Let `M` and `N` be modules over a commutative ring `R` whose third exterior powers vanish, for
instance free modules of rank two. The exterior square of `U = M × N` splits as

`⋀²U = W ⊕ W₀`,

where the mixed summand `W = TauCeti.exteriorPower.prodSquareMixed R M N` is the image of `M ⊗ N`
under `m ⊗ n ↦ (m, 0) ∧ (0, n)` and the diagonal summand
`W₀ = TauCeti.exteriorPower.prodSquareDiag R M N` is `⋀²M ⊕ ⋀²N`
(`TauCeti.exteriorPower.isCompl_prodSquareMixed_prodSquareDiag`).

The wedge product `⋀²U × ⋀²U → ⋀⁴U` kills `W ∧ W₀`, `W₀ ∧ W`, `⋀²M ∧ ⋀²M` and `⋀²N ∧ ⋀²N`, since
each of these products has three factors from `M` or three from `N`. When `M` and `N` are free
and `U` has rank four, the wedge pairing to a trivialisation of `⋀⁴U` is perfect, and
each summand is therefore the annihilator of the others: `W` is the annihilator of `W₀`, `W₀`
that of `W`, and `⋀²N` the annihilator of `W ⊕ ⋀²N`.

Now let `H` be a `σ`-sesquilinear form on `U` for which `M` and `N` are orthogonal, that is
`U = M ⊥ N`. Then the Gram form `h` of `H` on `⋀²U` makes `W ⊥ W₀` and `⋀²M ⊥ ⋀²N`. Since the
exterior operator `L` of `H` (`LinearMap.IsExteriorStar`) turns `h` into the wedge pairing,
`L` preserves `W` and `W₀`, and it maps `⋀²M` into `⋀²N` and `⋀²N` into `⋀²M` (an exchange of
the two lines when `L` is bijective). Neither Hermitian symmetry nor nondegeneracy of `H` is
needed, and `σ` is arbitrary.

On the mixed summand, identified with `M ⊗ N`, both structures are tensor products of structures on
the two planes. The Gram form is `h (m ⊗ n, m' ⊗ n') = H₁ m m' * H₂ n n'`, where `H₁` and `H₂` are
the restrictions of `H` to `M` and `N`. When `M` and `N` are free of rank two with trivialisations
`vol₁` and `vol₂` of `⋀²M` and `⋀²N`, and `vol (x ∧ y) = -(vol₁ x * vol₂ y)` for `x ∈ ⋀²M` and
`y ∈ ⋀²N` (the orientation `vol (e₁ ∧ e₂ ∧ e₃ ∧ e₄) = -1` of Ichino–Prasanna for bases with
`vol₁ (e₁ ∧ e₂) = vol₂ (e₃ ∧ e₄) = 1`), the exterior operator is `L (m ⊗ n) = L₁ m ⊗ L₂ n`, where
`L₁` and `L₂` are the plane operators (`LinearMap.planeStar`) of `H₁` and `H₂`.

This is the two-plane decomposition of Ichino–Prasanna, (5.11): for `U = U₁ ⊥ U₂` with
quaternionic planes `U₁`, `U₂`, the summands `W = U₁ ⊗ U₂` and `W₀ = ⋀²U₁ ⊕ ⋀²U₂` of `⋀²U` are
stable under the right action of the quaternion algebra, in which `j` acts by `L`.

## Main results

* `TauCeti.exteriorPower.wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag`,
  `TauCeti.exteriorPower.wedge_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed`: the
  vanishing wedge products.
* `TauCeti.exteriorPower.mem_prodSquareMixed_iff_forall_wedgePairing`,
  `TauCeti.exteriorPower.mem_prodSquareDiag_iff_forall_wedgePairing`,
  `TauCeti.exteriorPower.mem_range_map_inl_iff_forall_wedgePairing`,
  `TauCeti.exteriorPower.mem_range_map_inr_iff_forall_wedgePairing`: the summands as
  annihilators for the wedge pairing.
* `LinearMap.sesqExteriorPower_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag`,
  `LinearMap.sesqExteriorPower_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed`:
  the orthogonality of the summands for the Gram form of an orthogonal sum. (That of `⋀²M` and
  `⋀²N` is the general `LinearMap.sesqExteriorPower_map_map_eq_zero`.)
* `LinearMap.IsExteriorStar.apply_mem_prodSquareMixed`,
  `LinearMap.IsExteriorStar.apply_mem_prodSquareDiag`: the exterior operator preserves both
  summands.
* `LinearMap.IsExteriorStar.apply_map_inl_mem_range_map_inr`,
  `LinearMap.IsExteriorStar.apply_map_inr_mem_range_map_inl`: it maps `⋀²M` into `⋀²N` and
  `⋀²N` into `⋀²M`.
* `LinearMap.sesqExteriorPower_prodSquareMixedEquiv_tmul`: the Gram form on the mixed summand is
  the tensor product of the restrictions of `H` to the two factors.
* `TauCeti.exteriorPower.wedgePairing_prodSquareMixedEquiv_tmul`: the wedge pairing of two mixed
  wedges is minus the wedge pairing of their `⋀²M` and `⋀²N` parts.
* `LinearMap.IsExteriorStar.apply_prodSquareMixedEquiv_tmul`: on the mixed summand of two planes,
  the exterior operator is the tensor product of the two plane operators.
* `TauCeti.exteriorPower.wedgePairing_exteriorPowerFinrankEquiv_map_inl_map_inr`: for bases of two
  planes, the trivialisation of the concatenated basis pairs `⋀²M` with `⋀²N` by the product of
  the two plane trivialisations, so its negative satisfies the normalisation above.
* `LinearMap.sesqVolume_eq_sesqVolume_mul_sesqVolume`: the volume of an orthogonal sum of two
  planes is the product of their volumes.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*, (5.11) and
  Proposition 5.10.
-/

public section

open Module _root_.exteriorPower
open scoped TensorProduct

namespace TauCeti.exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-! ### Vanishing wedge products -/

section Wedge

/-- The product of an element of the mixed summand with the image of `⋀²M` vanishes in the
exterior algebra, since it has three factors from `M`. -/
private theorem coe_prodSquareMixedEquiv_mul_coe_map_inl [Subsingleton (⋀[R]^3 M)]
    (t : M ⊗[R] N) (x : ⋀[R]^2 M) :
    ((prodSquareMixedEquiv R M N t : ⋀[R]^2 (M × N)) : _root_.ExteriorAlgebra R (M × N)) *
      (map 2 (LinearMap.inl R M N) x : _root_.ExteriorAlgebra R (M × N)) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
    rw [coe_prodSquareMixedEquiv_apply, TensorProduct.map_tmul, wedgeTwo_tmul, coe_ιMulti_two,
      mul_assoc, TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _) (map 2 _ x).property, mul_smul_comm,
      ← mul_assoc, TauCeti.ExteriorAlgebra.ι_mul_coe_map_eq_zero, zero_mul, smul_zero]
  | add s t hs ht => rw [map_add, Submodule.coe_add, Submodule.coe_add, add_mul, hs, ht, add_zero]

/-- The product of an element of the mixed summand with the image of `⋀²N` vanishes in the
exterior algebra, since it has three factors from `N`. -/
private theorem coe_prodSquareMixedEquiv_mul_coe_map_inr [Subsingleton (⋀[R]^3 N)]
    (t : M ⊗[R] N) (y : ⋀[R]^2 N) :
    ((prodSquareMixedEquiv R M N t : ⋀[R]^2 (M × N)) : _root_.ExteriorAlgebra R (M × N)) *
      (map 2 (LinearMap.inr R M N) y : _root_.ExteriorAlgebra R (M × N)) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
    rw [coe_prodSquareMixedEquiv_apply, TensorProduct.map_tmul, wedgeTwo_tmul, coe_ιMulti_two,
      mul_assoc, TauCeti.ExteriorAlgebra.ι_mul_coe_map_eq_zero, mul_zero]
  | add s t hs ht => rw [map_add, Submodule.coe_add, Submodule.coe_add, add_mul, hs, ht, add_zero]

variable [Subsingleton (⋀[R]^3 M)] [Subsingleton (⋀[R]^3 N)]

/-- **The mixed summand wedges to zero against the diagonal summand**: if `⋀³M` and `⋀³N` vanish,
then `x ∧ y = 0` for `x` in the mixed summand and `y` in the diagonal summand of `⋀²(M × N)`. -/
theorem wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag {x y : ⋀[R]^2 (M × N)}
    (hx : x ∈ prodSquareMixed R M N) (hy : y ∈ prodSquareDiag R M N) :
    wedge R (M × N) 2 2 x y = 0 := by
  obtain ⟨t, rfl⟩ := mem_prodSquareMixed_iff_exists.1 hx
  obtain ⟨a, b, rfl⟩ := mem_prodSquareDiag_iff_exists.1 hy
  apply Subtype.ext
  rw [coe_wedge, Submodule.coe_add, mul_add, coe_prodSquareMixedEquiv_mul_coe_map_inl,
    coe_prodSquareMixedEquiv_mul_coe_map_inr, add_zero, ZeroMemClass.coe_zero]

/-- **The diagonal summand wedges to zero against the mixed summand**: if `⋀³M` and `⋀³N` vanish,
then `x ∧ y = 0` for `x` in the diagonal summand and `y` in the mixed summand of `⋀²(M × N)`. -/
theorem wedge_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed {x y : ⋀[R]^2 (M × N)}
    (hx : x ∈ prodSquareDiag R M N) (hy : y ∈ prodSquareMixed R M N) :
    wedge R (M × N) 2 2 x y = 0 := by
  apply Subtype.ext
  have h := congrArg Subtype.val (wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag hy hx)
  rw [coe_wedge, ZeroMemClass.coe_zero] at h
  rw [coe_wedge, TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem x.property y.property,
    h, smul_zero, ZeroMemClass.coe_zero]

end Wedge

/-! ### The summands as annihilators for the wedge pairing -/

section Annihilator

variable [Module.Free R M] [Module.Free R N]
  (vol : ⋀[R]^(finrank R (M × N)) (M × N) ≃ₗ[R] R) (hkk : 2 + 2 = finrank R (M × N))

variable [Subsingleton (⋀[R]^3 M)] [Subsingleton (⋀[R]^3 N)]

/-- **The mixed summand is the annihilator of the diagonal summand**: for free `M` and `N`
with vanishing third exterior powers, `x ∈ ⋀²(M × N)` lies in the mixed summand exactly when its
wedge pairing with the diagonal summand vanishes. -/
theorem mem_prodSquareMixed_iff_forall_wedgePairing {x : ⋀[R]^2 (M × N)} :
    x ∈ prodSquareMixed R M N ↔ ∀ y ∈ prodSquareDiag R M N, wedgePairing vol hkk x y = 0 :=
  mem_iff_forall_wedgePairing_of_codisjoint vol hkk
    isCompl_prodSquareMixed_prodSquareDiag.codisjoint
    isCompl_prodSquareMixed_prodSquareDiag.symm.codisjoint
    (fun _ hx _ hy ↦ wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag hx hy)
    fun _ hx _ hy ↦ wedge_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed hx hy

/-- **The diagonal summand is the annihilator of the mixed summand**: for free `M` and `N`
with vanishing third exterior powers, `x ∈ ⋀²(M × N)` lies in the diagonal summand exactly when
its wedge pairing with the mixed summand vanishes. -/
theorem mem_prodSquareDiag_iff_forall_wedgePairing {x : ⋀[R]^2 (M × N)} :
    x ∈ prodSquareDiag R M N ↔ ∀ y ∈ prodSquareMixed R M N, wedgePairing vol hkk x y = 0 :=
  mem_iff_forall_wedgePairing_of_codisjoint vol hkk
    isCompl_prodSquareMixed_prodSquareDiag.symm.codisjoint
    isCompl_prodSquareMixed_prodSquareDiag.codisjoint
    (fun _ hx _ hy ↦ wedge_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed hx hy)
    fun _ hx _ hy ↦ wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag hx hy

/-- Let `⋀⁴P₁` and `⋀⁴P₂` vanish. If the images of `⋀²P₁` under `f` and `⋀²P₂` under `g`
together span the diagonal summand, then the image of `⋀²P₂` is the annihilator of the mixed
summand and of itself. This is the common argument for the lines `⋀²M` and `⋀²N`. -/
private theorem mem_range_map_iff_forall_wedgePairing {P₁ P₂ : Type*} [AddCommGroup P₁]
    [Module R P₁] [AddCommGroup P₂] [Module R P₂] [Subsingleton (⋀[R]^(2 + 2) P₁)]
    [Subsingleton (⋀[R]^(2 + 2) P₂)] (f : P₁ →ₗ[R] M × N) (g : P₂ →ₗ[R] M × N)
    (hfg : LinearMap.range (map 2 f) ⊔ LinearMap.range (map 2 g) = prodSquareDiag R M N)
    {x : ⋀[R]^2 (M × N)} :
    x ∈ LinearMap.range (map 2 g) ↔
      (∀ y ∈ prodSquareMixed R M N, wedgePairing vol hkk x y = 0) ∧
        ∀ b, wedgePairing vol hkk x (map 2 g b) = 0 := by
  have hf (a : ⋀[R]^2 P₁) : map 2 f a ∈ prodSquareDiag R M N :=
    hfg ▸ Submodule.mem_sup_left (LinearMap.mem_range_self _ a)
  have hg (b : ⋀[R]^2 P₂) : map 2 g b ∈ prodSquareDiag R M N :=
    hfg ▸ Submodule.mem_sup_right (LinearMap.mem_range_self _ b)
  have htop : prodSquareMixed R M N ⊔ (LinearMap.range (map 2 f) ⊔ LinearMap.range (map 2 g)) = ⊤ :=
    hfg ▸ isCompl_prodSquareMixed_prodSquareDiag.sup_eq_top
  rw [mem_iff_forall_wedgePairing_of_codisjoint vol hkk
    (P' := prodSquareMixed R M N ⊔ LinearMap.range (map 2 f))
    (Q := prodSquareMixed R M N ⊔ LinearMap.range (map 2 g)) (Q' := LinearMap.range (map 2 f))
    (codisjoint_iff.2 (by rw [sup_comm, sup_assoc, htop]))
    (codisjoint_iff.2 (by rw [sup_assoc, sup_comm (LinearMap.range (map 2 g)), htop]))]
  · refine ⟨fun h ↦ ⟨fun y hy ↦ h y (Submodule.mem_sup_left hy), fun b ↦
      h _ (Submodule.mem_sup_right (LinearMap.mem_range_self _ b))⟩, fun ⟨hW, hgg⟩ y hy ↦ ?_⟩
    obtain ⟨w, hw, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add, hW w hw, hgg b, add_zero]
  · rintro _ ⟨b, rfl⟩ y hy
    obtain ⟨w, hw, _, ⟨b', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add, wedge_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed (hg b) hw,
      wedge_map_map_eq_zero, add_zero]
  · rintro x hx _ ⟨a, rfl⟩
    obtain ⟨w, hw, _, ⟨a', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, LinearMap.add_apply,
      wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag hw (hf a),
      wedge_map_map_eq_zero, add_zero]

/-- **The line `⋀²N` is the annihilator of the mixed summand and of `⋀²N`**: for free `M` and
`N` with vanishing third exterior powers, `x ∈ ⋀²(M × N)` lies in the image of `⋀²N` exactly when
its wedge pairing with the mixed summand and with the image of `⋀²N` vanishes. -/
theorem mem_range_map_inr_iff_forall_wedgePairing {x : ⋀[R]^2 (M × N)} :
    x ∈ LinearMap.range (map 2 (LinearMap.inr R M N)) ↔
      (∀ y ∈ prodSquareMixed R M N, wedgePairing vol hkk x y = 0) ∧
        ∀ b, wedgePairing vol hkk x (map 2 (LinearMap.inr R M N) b) = 0 := by
  have : Subsingleton (⋀[R]^(2 + 2) M) := subsingleton_of_le (k := 3) (by norm_num)
  have : Subsingleton (⋀[R]^(2 + 2) N) := subsingleton_of_le (k := 3) (by norm_num)
  exact mem_range_map_iff_forall_wedgePairing vol hkk _ _ prodSquareDiag_eq_sup.symm

/-- **The line `⋀²M` is the annihilator of the mixed summand and of `⋀²M`**: for free `M` and
`N` with vanishing third exterior powers, `x ∈ ⋀²(M × N)` lies in the image of `⋀²M` exactly when
its wedge pairing with the mixed summand and with the image of `⋀²M` vanishes. -/
theorem mem_range_map_inl_iff_forall_wedgePairing {x : ⋀[R]^2 (M × N)} :
    x ∈ LinearMap.range (map 2 (LinearMap.inl R M N)) ↔
      (∀ y ∈ prodSquareMixed R M N, wedgePairing vol hkk x y = 0) ∧
        ∀ a, wedgePairing vol hkk x (map 2 (LinearMap.inl R M N) a) = 0 := by
  have : Subsingleton (⋀[R]^(2 + 2) M) := subsingleton_of_le (k := 3) (by norm_num)
  have : Subsingleton (⋀[R]^(2 + 2) N) := subsingleton_of_le (k := 3) (by norm_num)
  exact mem_range_map_iff_forall_wedgePairing vol hkk _ _ (by rw [sup_comm, prodSquareDiag_eq_sup])

end Annihilator

end TauCeti.exteriorPower

/-! ### The Gram form of an orthogonal sum -/

namespace LinearMap

open TauCeti.exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {σ : R →+* R} {H : M × N →ₛₗ[σ] M × N →ₗ[R] R}

variable (h₁ : ∀ m n, H (m, 0) (0, n) = 0) (h₂ : ∀ m n, H (0, n) (m, 0) = 0)
include h₁ h₂

omit h₁ in
/-- The mixed summand is orthogonal to the image of `⋀²M`. -/
private theorem sesqExteriorPower_prodSquareMixedEquiv_map_inl_eq_zero (t : M ⊗[R] N)
    (a : ⋀[R]^2 M) :
    H.sesqExteriorPower 2 (prodSquareMixedEquiv R M N t) (map 2 (LinearMap.inl R M N) a) = 0 :=
  apply_eq_zero_of_span_eq_top _
    ((prodSquareMixed R M N).subtype ∘ₗ (prodSquareMixedEquiv R M N).toLinearMap) _
    (TensorProduct.span_tmul_eq_top R M N) (ιMulti_span R 2 M)
    (by
      rintro _ ⟨m, n, rfl⟩ _ ⟨v, rfl⟩
      simp [map_apply_ιMulti, Matrix.det_fin_two, h₂]) t a

omit h₂ in
/-- The mixed summand is orthogonal to the image of `⋀²N`. -/
private theorem sesqExteriorPower_prodSquareMixedEquiv_map_inr_eq_zero (t : M ⊗[R] N)
    (b : ⋀[R]^2 N) :
    H.sesqExteriorPower 2 (prodSquareMixedEquiv R M N t) (map 2 (LinearMap.inr R M N) b) = 0 :=
  apply_eq_zero_of_span_eq_top _
    ((prodSquareMixed R M N).subtype ∘ₗ (prodSquareMixedEquiv R M N).toLinearMap) _
    (TensorProduct.span_tmul_eq_top R M N) (ιMulti_span R 2 N)
    (by
      rintro _ ⟨m, n, rfl⟩ _ ⟨v, rfl⟩
      simp [map_apply_ιMulti, Matrix.det_fin_two, h₁]) t b

omit h₂ in
/-- The image of `⋀²M` is orthogonal to the mixed summand. -/
private theorem sesqExteriorPower_map_inl_prodSquareMixedEquiv_eq_zero (a : ⋀[R]^2 M)
    (t : M ⊗[R] N) :
    H.sesqExteriorPower 2 (map 2 (LinearMap.inl R M N) a) (prodSquareMixedEquiv R M N t) = 0 :=
  apply_eq_zero_of_span_eq_top _ _
    ((prodSquareMixed R M N).subtype ∘ₗ (prodSquareMixedEquiv R M N).toLinearMap)
    (ιMulti_span R 2 M) (TensorProduct.span_tmul_eq_top R M N)
    (by
      rintro _ ⟨v, rfl⟩ _ ⟨m, n, rfl⟩
      simp [map_apply_ιMulti, Matrix.det_fin_two, h₁]) a t

omit h₁ in
/-- The image of `⋀²N` is orthogonal to the mixed summand. -/
private theorem sesqExteriorPower_map_inr_prodSquareMixedEquiv_eq_zero (b : ⋀[R]^2 N)
    (t : M ⊗[R] N) :
    H.sesqExteriorPower 2 (map 2 (LinearMap.inr R M N) b) (prodSquareMixedEquiv R M N t) = 0 :=
  apply_eq_zero_of_span_eq_top _ _
    ((prodSquareMixed R M N).subtype ∘ₗ (prodSquareMixedEquiv R M N).toLinearMap)
    (ιMulti_span R 2 N) (TensorProduct.span_tmul_eq_top R M N)
    (by
      rintro _ ⟨v, rfl⟩ _ ⟨m, n, rfl⟩
      simp [map_apply_ιMulti, Matrix.det_fin_two, h₂]) b t

/-- **`W ⊥ W₀`**: if `M` and `N` are orthogonal for `H` on `M × N`, the Gram form of `H` on
`⋀²(M × N)` pairs the mixed summand with the diagonal summand to zero. -/
theorem sesqExteriorPower_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag
    {x y : ⋀[R]^2 (M × N)} (hx : x ∈ prodSquareMixed R M N) (hy : y ∈ prodSquareDiag R M N) :
    H.sesqExteriorPower 2 x y = 0 := by
  obtain ⟨t, rfl⟩ := mem_prodSquareMixed_iff_exists.1 hx
  obtain ⟨a, b, rfl⟩ := mem_prodSquareDiag_iff_exists.1 hy
  rw [map_add, sesqExteriorPower_prodSquareMixedEquiv_map_inl_eq_zero h₂,
    sesqExteriorPower_prodSquareMixedEquiv_map_inr_eq_zero h₁, add_zero]

/-- **`W₀ ⊥ W`**: if `M` and `N` are orthogonal for `H` on `M × N`, the Gram form of `H` on
`⋀²(M × N)` pairs the diagonal summand with the mixed summand to zero. -/
theorem sesqExteriorPower_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed
    {x y : ⋀[R]^2 (M × N)} (hx : x ∈ prodSquareDiag R M N) (hy : y ∈ prodSquareMixed R M N) :
    H.sesqExteriorPower 2 x y = 0 := by
  obtain ⟨a, b, rfl⟩ := mem_prodSquareDiag_iff_exists.1 hx
  obtain ⟨t, rfl⟩ := mem_prodSquareMixed_iff_exists.1 hy
  rw [map_add, LinearMap.add_apply, sesqExteriorPower_map_inl_prodSquareMixedEquiv_eq_zero h₁,
    sesqExteriorPower_map_inr_prodSquareMixedEquiv_eq_zero h₂, add_zero]

omit h₂ in
/-- **The Gram form on the mixed summand**: if `H (m, 0) (0, n) = 0` for all `m` and `n`, then the
Gram form of `H` pairs `(m, 0) ∧ (0, n)` with `(m', 0) ∧ (0, n')` to
`H (m, 0) (m', 0) * H (0, n) (0, n')`. So on the mixed summand, identified with `M ⊗ N`, it is the
tensor product of the restrictions of `H` to `M` and to `N`. -/
theorem sesqExteriorPower_prodSquareMixedEquiv_tmul (m m' : M) (n n' : N) :
    H.sesqExteriorPower 2 (prodSquareMixedEquiv R M N (m ⊗ₜ n))
        (prodSquareMixedEquiv R M N (m' ⊗ₜ n')) = H (m, 0) (m', 0) * H (0, n) (0, n') := by
  simp [sesqExteriorPower_ιMulti_ιMulti, Matrix.det_fin_two, h₁]

/-! ### The exterior operator preserves the summands -/

variable [Subsingleton (⋀[R]^3 M)] [Subsingleton (⋀[R]^3 N)] [Module.Free R M] [Module.Free R N]
  {vol : ⋀[R]^(finrank R (M × N)) (M × N) ≃ₗ[R] R} {hkk : 2 + 2 = finrank R (M × N)}
  {L : ⋀[R]^2 (M × N) →ₛₗ[σ] ⋀[R]^2 (M × N)}

/-- **The exterior operator preserves the mixed summand**: if `M` and `N` are free with vanishing
`⋀³` (for instance of rank two) and orthogonal for `H` on `M × N`, the exterior operator `L` of
`H` on `⋀²(M × N)` maps the mixed summand `M ⊗ N` into itself. -/
theorem IsExteriorStar.apply_mem_prodSquareMixed (hL : IsExteriorStar H vol hkk L) :
    ∀ x ∈ prodSquareMixed R M N, L x ∈ prodSquareMixed R M N := fun _ hx ↦
  (mem_prodSquareMixed_iff_forall_wedgePairing vol hkk).2 fun y hy ↦ by
    rw [isExteriorStar_iff.1 hL]
    exact sesqExteriorPower_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag h₁ h₂ hx hy

/-- **The exterior operator preserves the diagonal summand**: if `M` and `N` are free with
vanishing `⋀³` (for instance of rank two) and orthogonal for `H` on `M × N`, the exterior operator
`L` of `H` on `⋀²(M × N)` maps the diagonal summand `⋀²M ⊕ ⋀²N` into itself. -/
theorem IsExteriorStar.apply_mem_prodSquareDiag (hL : IsExteriorStar H vol hkk L) :
    ∀ x ∈ prodSquareDiag R M N, L x ∈ prodSquareDiag R M N := fun _ hx ↦
  (mem_prodSquareDiag_iff_forall_wedgePairing vol hkk).2 fun y hy ↦ by
    rw [isExteriorStar_iff.1 hL]
    exact sesqExteriorPower_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed h₁ h₂ hx hy

omit h₂ in
/-- **The exterior operator maps `⋀²M` into `⋀²N`**: if `M` and `N` are free with vanishing
`⋀³` (for instance of rank two) and `H (m, 0) (0, n) = 0` for all `m` and `n`, the exterior
operator `L` of `H` on `⋀²(M × N)` maps the image of `⋀²M` into the image of `⋀²N`. -/
theorem IsExteriorStar.apply_map_inl_mem_range_map_inr (hL : IsExteriorStar H vol hkk L)
    (a : ⋀[R]^2 M) :
    L (map 2 (LinearMap.inl R M N) a) ∈ LinearMap.range (map 2 (LinearMap.inr R M N)) := by
  refine (mem_range_map_inr_iff_forall_wedgePairing vol hkk).2 ⟨fun y hy ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := mem_prodSquareMixed_iff_exists.1 hy
    rw [isExteriorStar_iff.1 hL]
    exact sesqExteriorPower_map_inl_prodSquareMixedEquiv_eq_zero h₁ a t
  · rw [isExteriorStar_iff.1 hL]
    exact sesqExteriorPower_map_map_eq_zero h₁ 2 a b

omit h₁ in
/-- **The exterior operator maps `⋀²N` into `⋀²M`**: if `M` and `N` are free with vanishing
`⋀³` (for instance of rank two) and `H (0, n) (m, 0) = 0` for all `m` and `n`, the exterior
operator `L` of `H` on `⋀²(M × N)` maps the image of `⋀²N` into the image of `⋀²M`. -/
theorem IsExteriorStar.apply_map_inr_mem_range_map_inl (hL : IsExteriorStar H vol hkk L)
    (b : ⋀[R]^2 N) :
    L (map 2 (LinearMap.inr R M N) b) ∈ LinearMap.range (map 2 (LinearMap.inl R M N)) := by
  refine (mem_range_map_inl_iff_forall_wedgePairing vol hkk).2 ⟨fun y hy ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := mem_prodSquareMixed_iff_exists.1 hy
    rw [isExteriorStar_iff.1 hL]
    exact sesqExteriorPower_map_inr_prodSquareMixedEquiv_eq_zero h₂ b t
  · rw [isExteriorStar_iff.1 hL]
    exact sesqExteriorPower_map_map_eq_zero (fun n m ↦ h₂ m n) 2 b a

end LinearMap

/-! ### The exterior operator on the mixed summand of two planes -/

namespace TauCeti.exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **The wedge pairing on the mixed summand**: the wedge pairing of `(m, 0) ∧ (0, n)` with
`(m', 0) ∧ (0, n')` is minus the wedge pairing of the image of `m ∧ m' ∈ ⋀²M` with the image of
`n ∧ n' ∈ ⋀²N`. -/
theorem wedgePairing_prodSquareMixedEquiv_tmul
    (vol : ⋀[R]^(finrank R (M × N)) (M × N) ≃ₗ[R] R) (hkk : 2 + 2 = finrank R (M × N))
    (m m' : M) (n n' : N) :
    wedgePairing vol hkk (prodSquareMixedEquiv R M N (m ⊗ₜ n))
        (prodSquareMixedEquiv R M N (m' ⊗ₜ n')) =
      -wedgePairing vol hkk (map 2 (LinearMap.inl R M N) (ιMulti R 2 ![m, m']))
        (map 2 (LinearMap.inr R M N) (ιMulti R 2 ![n, n'])) := by
  set x := map 2 (LinearMap.inl R M N) (ιMulti R 2 ![m, m'])
  set y := map 2 (LinearMap.inr R M N) (ιMulti R 2 ![n, n'])
  have hz : (x : _root_.ExteriorAlgebra R (M × N)) * y ∈ ⋀[R]^(finrank R (M × N)) (M × N) := by
    rw [← hkk]
    exact SetLike.mul_mem_graded x.property y.property
  rw [wedgePairing_apply_eq_of_coe_mul_eq vol hkk x y ⟨_, hz⟩ rfl,
    wedgePairing_apply_eq_of_coe_mul_eq vol hkk _ _ (-⟨_, hz⟩), map_neg]
  have hswap := eq_neg_of_add_eq_zero_left
    (_root_.ExteriorAlgebra.ι_add_mul_swap (R := R) ((0 : M), n) (m', (0 : N)))
  simp only [x, y, coe_prodSquareMixedEquiv_tmul, map_apply_ιMulti, coe_ιMulti_two,
    NegMemClass.coe_neg, Matrix.comp_vec2, LinearMap.inl_apply, LinearMap.inr_apply]
  rw [mul_assoc, ← mul_assoc (_root_.ExteriorAlgebra.ι R ((0 : M), n)), hswap, neg_mul, mul_neg]
  simp only [mul_assoc]

/-- **The trivialisation of a concatenated basis on two planes**: for bases `b₁` of `M` and `b₂` of
`N` indexed by `Fin 2`, the wedge pairing of `b₁ 0 ∧ b₁ 1 ∈ ⋀²M` with `b₂ 0 ∧ b₂ 1 ∈ ⋀²N` is the
value of `vol` on the top vector of the basis `(b₁ 0, 0), (b₁ 1, 0), (0, b₂ 0), (0, b₂ 1)` of
`M × N`. -/
theorem wedgePairing_map_inl_ιMulti_map_inr_ιMulti [Nontrivial R] (b₁ : Basis (Fin 2) R M)
    (b₂ : Basis (Fin 2) R N) (vol : ⋀[R]^(finrank R (M × N)) (M × N) ≃ₗ[R] R)
    (hkk : 2 + 2 = finrank R (M × N)) :
    wedgePairing vol hkk (map 2 (LinearMap.inl R M N) (ιMulti R 2 b₁))
        (map 2 (LinearMap.inr R M N) (ιMulti R 2 b₂)) =
      vol ((b₁.prod b₂).reindex finSumFinEquiv).topVector := by
  refine wedgePairing_apply_eq_of_coe_mul_eq _ hkk _ _ _ ?_
  rw [Module.Basis.coe_topVector_eq_ιMulti _ hkk.symm]
  simp [map_apply_ιMulti, ExteriorAlgebra.ιMulti_apply, Matrix.vecTail, mul_assoc]
  -- The four indices of `Fin (2 + 2)` are `inl 0, inl 1, inr 0, inr 1` by definition.
  rfl

/-- **The product trivialisation of two planes**: for bases `b₁` of `M` and `b₂` of `N` indexed
by `Fin 2`, the trivialisation of `⋀⁴(M × N)` sending the top vector of the concatenated basis
`(b₁ 0, 0), (b₁ 1, 0), (0, b₂ 0), (0, b₂ 1)` to `1` pairs `x ∈ ⋀²M` with `y ∈ ⋀²N` to the product
of their coordinates against `b₁ 0 ∧ b₁ 1` and `b₂ 0 ∧ b₂ 1`. -/
theorem wedgePairing_exteriorPowerFinrankEquiv_map_inl_map_inr (b₁ : Basis (Fin 2) R M)
    (b₂ : Basis (Fin 2) R N) (hkk : 2 + 2 = finrank R (M × N)) (x : ⋀[R]^2 M) (y : ⋀[R]^2 N) :
    wedgePairing ((b₁.prod b₂).reindex finSumFinEquiv).exteriorPowerFinrankEquiv hkk
        (map 2 (LinearMap.inl R M N) x) (map 2 (LinearMap.inr R M N) y) =
      b₁.exteriorPowerTopEquiv x * b₂.exteriorPowerTopEquiv y := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  obtain ⟨r, rfl⟩ := b₁.exists_smul_ιMulti_eq x
  obtain ⟨s, rfl⟩ := b₂.exists_smul_ιMulti_eq y
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [wedgePairing_map_inl_ιMulti_map_inr_ιMulti]
  simp [Module.Basis.det_self, mul_comm]

end TauCeti.exteriorPower

namespace LinearMap

open TauCeti.exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {σ : R →+* R}

/-- **The exterior operator on the mixed summand is the tensor product of the plane operators**:
let `M` and `N` be free of rank two and orthogonal for `H` on `M × N`, let `H₁` and `H₂` be the
restrictions of `H` to `M` and `N`, and let the trivialisations satisfy
`vol (x ∧ y) = -(vol₁ x * vol₂ y)` for `x ∈ ⋀²M` and `y ∈ ⋀²N`. Then the exterior operator `L` of
`H` sends `(m, 0) ∧ (0, n)` to `(L₁ m, 0) ∧ (0, L₂ n)`, where `L₁` and `L₂` are the plane
operators of `H₁` relative to `vol₁` and of `H₂` relative to `vol₂`. -/
theorem IsExteriorStar.apply_prodSquareMixedEquiv_tmul [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N] {H : M × N →ₛₗ[σ] M × N →ₗ[R] R}
    {vol : ⋀[R]^(finrank R (M × N)) (M × N) ≃ₗ[R] R} {hkk : 2 + 2 = finrank R (M × N)}
    {L : ⋀[R]^2 (M × N) →ₛₗ[σ] ⋀[R]^2 (M × N)} (hL : IsExteriorStar H vol hkk L)
    (h₁ : ∀ m n, H (m, 0) (0, n) = 0) (h₂ : ∀ m n, H (0, n) (m, 0) = 0)
    {H₁ : M →ₛₗ[σ] M →ₗ[R] R} {H₂ : N →ₛₗ[σ] N →ₗ[R] R}
    (hH₁ : ∀ m m', H (m, 0) (m', 0) = H₁ m m') (hH₂ : ∀ n n', H (0, n) (0, n') = H₂ n n')
    {vol₁ : ⋀[R]^2 M ≃ₗ[R] R} {vol₂ : ⋀[R]^2 N ≃ₗ[R] R} (hM : finrank R M = 2)
    (hN : finrank R N = 2)
    (hvol : ∀ x y, wedgePairing vol hkk (map 2 (LinearMap.inl R M N) x)
      (map 2 (LinearMap.inr R M N) y) = -(vol₁ x * vol₂ y)) (m : M) (n : N) :
    L (prodSquareMixedEquiv R M N (m ⊗ₜ n)) =
      prodSquareMixedEquiv R M N (H₁.planeStar vol₁ hM m ⊗ₜ H₂.planeStar vol₂ hN n) := by
  have : Subsingleton (⋀[R]^3 M) :=
    ⟨fun x y ↦ by rw [eq_zero_of_finrank_lt 3 (by omega) x, eq_zero_of_finrank_lt 3 (by omega) y]⟩
  have : Subsingleton (⋀[R]^3 N) :=
    ⟨fun x y ↦ by rw [eq_zero_of_finrank_lt 3 (by omega) x, eq_zero_of_finrank_lt 3 (by omega) y]⟩
  -- Both sides lie in the mixed summand; compare their wedge pairings with `W` and with `W₀`.
  refine wedgePairing_injective vol hkk (LinearMap.ext fun y ↦ ?_)
  obtain ⟨w, z, hw, hz, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 isCompl_prodSquareMixed_prodSquareDiag.codisjoint y
  rw [map_add, map_add, isExteriorStar_iff.1 hL, isExteriorStar_iff.1 hL,
    sesqExteriorPower_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag h₁ h₂
      (Submodule.coe_mem _) hz,
    wedgePairing_eq_zero_of_wedge_eq_zero vol hkk
      (wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag (Submodule.coe_mem _) hz)]
  obtain ⟨t, rfl⟩ := mem_prodSquareMixed_iff_exists.1 hw
  induction t using TensorProduct.inductionOn with
  | tmul m' n' =>
    rw [sesqExteriorPower_prodSquareMixedEquiv_tmul h₁, wedgePairing_prodSquareMixedEquiv_tmul,
      hvol, neg_neg, apply_ιMulti_planeStar, apply_ιMulti_planeStar, hH₁, hH₂]
  | add s t hs ht => simp_all [map_add]

/-- **The volume of an orthogonal sum of two planes** is the product of the volumes: let `M` and
`N` be free with `H (m, 0) (0, n) = 0`, let `H₁` and `H₂` be the restrictions of `H` to
`M` and `N`, and let the trivialisations satisfy `vol (x ∧ y) = -(vol₁ x * vol₂ y)` for
`x ∈ ⋀²M` and `y ∈ ⋀²N`. Then the volume of `H` relative to `vol` is the product of the volumes of
`H₁` relative to `vol₁` and of `H₂` relative to `vol₂`. The sign in the normalisation does not
matter, since the volume only changes by the norm `σ (-1) * (-1) = 1`. The trivialisations force
`M` and `N` to be of rank two. -/
theorem sesqVolume_eq_sesqVolume_mul_sesqVolume [Module.Free R M] [Module.Free R N]
    {H : M × N →ₛₗ[σ] M × N →ₗ[R] R} {vol : ⋀[R]^(finrank R (M × N)) (M × N) ≃ₗ[R] R}
    {hkk : 2 + 2 = finrank R (M × N)} (h₁ : ∀ m n, H (m, 0) (0, n) = 0)
    {H₁ : M →ₛₗ[σ] M →ₗ[R] R} {H₂ : N →ₛₗ[σ] N →ₗ[R] R}
    (hH₁ : ∀ m m', H (m, 0) (m', 0) = H₁ m m') (hH₂ : ∀ n n', H (0, n) (0, n') = H₂ n n')
    {vol₁ : ⋀[R]^2 M ≃ₗ[R] R} {vol₂ : ⋀[R]^2 N ≃ₗ[R] R}
    (hvol : ∀ x y, wedgePairing vol hkk (map 2 (LinearMap.inl R M N) x)
      (map 2 (LinearMap.inr R M N) y) = -(vol₁ x * vol₂ y)) :
    H.sesqVolume vol = H₁.sesqVolume vol₁ * H₂.sesqVolume vol₂ := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  -- `M × N` has rank four, so `M` and `N` are finite; `⋀²M ≃ R` then forces rank two.
  have : Module.Finite R (M × N) := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite R M := Module.Finite.of_surjective (fst R M N) Prod.fst_surjective
  have : Module.Finite R N := Module.Finite.of_surjective (snd R M N) Prod.snd_surjective
  have hM : finrank R M = 2 := by
    simpa [Nat.choose_eq_one_iff] using vol₁.finrank_eq
  have hN : finrank R N = 2 := by
    simpa [Nat.choose_eq_one_iff] using vol₂.finrank_eq
  set b₁ := Module.finBasisOfFinrankEq R M hM
  set b₂ := Module.finBasisOfFinrankEq R N hN
  set e := (b₁.prod b₂).reindex finSumFinEquiv
  have hfin : finrank R (M × N) = 4 := hkk.symm
  -- The Gram matrix of `e` is block lower triangular, with the Gram matrices of `b₁` and `b₂` on
  -- the diagonal.
  have hdet : (Matrix.of fun i j ↦ H ((e ∘ finCongr hfin) i) ((e ∘ finCongr hfin) j)).det =
      (Matrix.of fun i j ↦ H₁ (b₁ i) (b₁ j)).det * (Matrix.of fun i j ↦ H₂ (b₂ i) (b₂ j)).det := by
    rw [← Matrix.det_fromBlocks_zero₁₂ _ (Matrix.of fun i j ↦ H (0, b₂ i) (b₁ j, 0)),
      ← Matrix.det_submatrix_equiv_self
        ((finCongr hfin).trans (finSumFinEquiv (m := 2) (n := 2)).symm)]
    congr 1
    ext i j
    simp only [Function.comp_apply, e, Module.Basis.reindex_apply, Matrix.of_apply,
      Matrix.submatrix_apply, Equiv.trans_apply]
    rcases (finSumFinEquiv (m := 2) (n := 2)).symm (finCongr hfin i) with i | i <;>
      rcases (finSumFinEquiv (m := 2) (n := 2)).symm (finCongr hfin j) with j | j <;>
      simp [hH₁, hH₂, h₁]
  -- Compare the Gram determinants of `e`, `b₁` and `b₂`, and cancel the units `σ cᵢ * cᵢ`.
  have h := H.mul_sesqVolume_eq_det vol (e ∘ finCongr hfin) (e ∘ finCongr hfin)
  rw [← e.topVector_eq_ιMulti hfin, ← wedgePairing_map_inl_ιMulti_map_inr_ιMulti _ _ _ hkk,
    hvol, hdet, ← H₁.mul_sesqVolume_eq_det vol₁ b₁ b₁, ← H₂.mul_sesqVolume_eq_det vol₂ b₂ b₂,
    map_neg, map_mul] at h
  have hu := ((b₁.isUnit_apply_ιMulti vol₁).map σ).mul (b₁.isUnit_apply_ιMulti vol₁) |>.mul
    (((b₂.isUnit_apply_ιMulti vol₂).map σ).mul (b₂.isUnit_apply_ιMulti vol₂))
  exact hu.mul_left_cancel (by linear_combination h)

end LinearMap
