/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ExteriorStar
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Square

import TauCeti.LinearAlgebra.ExteriorPower.Basic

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
each of these products has three factors from `M` or three from `N`. When `M` and `N` are free,
so that `U` is free of rank four and the wedge pairing to a trivialisation of `⋀⁴U` is perfect,
each summand is therefore the annihilator of the others: `W` is the annihilator of `W₀`, `W₀`
that of `W`, and `⋀²N` the annihilator of `W ⊕ ⋀²N`.

Now let `H` be a `σ`-sesquilinear form on `U` for which `M` and `N` are orthogonal, that is
`U = M ⊥ N`. Then the Gram form `h` of `H` on `⋀²U` makes `W ⊥ W₀` and `⋀²M ⊥ ⋀²N`. Since the
exterior operator `L` of `H` (`LinearMap.IsExteriorStar`) turns `h` into the wedge pairing,
`L` preserves `W` and `W₀`, and it exchanges the lines `⋀²M` and `⋀²N`. Neither Hermitian symmetry
nor nondegeneracy of `H` is needed, and `σ` is arbitrary.

This is the two-plane decomposition of Ichino–Prasanna, (5.11): for `U = U₁ ⊥ U₂` with
quaternionic planes `U₁`, `U₂`, the summands `W = U₁ ⊗ U₂` and `W₀ = ⋀²U₁ ⊕ ⋀²U₂` of `⋀²U` are
stable under the right action of the quaternion algebra, in which `j` acts by `L`.

## Main results

* `TauCeti.exteriorPower.wedge_map_map_eq_zero`,
  `TauCeti.exteriorPower.wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag`,
  `TauCeti.exteriorPower.wedge_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed`: the
  vanishing wedge products.
* `TauCeti.exteriorPower.mem_prodSquareMixed_iff_forall_wedgePairing`,
  `TauCeti.exteriorPower.mem_prodSquareDiag_iff_forall_wedgePairing`,
  `TauCeti.exteriorPower.mem_range_map_inl_iff_forall_wedgePairing`,
  `TauCeti.exteriorPower.mem_range_map_inr_iff_forall_wedgePairing`: the summands as
  annihilators for the wedge pairing.
* `LinearMap.sesqExteriorPower_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag`,
  `LinearMap.sesqExteriorPower_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed`,
  `LinearMap.sesqExteriorPower_map_inl_map_inr`, `LinearMap.sesqExteriorPower_map_inr_map_inl`:
  the orthogonality of the summands for the Gram form of an orthogonal sum.
* `LinearMap.IsExteriorStar.apply_mem_prodSquareMixed`,
  `LinearMap.IsExteriorStar.apply_mem_prodSquareDiag`: the exterior operator preserves both
  summands.
* `LinearMap.IsExteriorStar.apply_map_inl_mem_range_map_inr`,
  `LinearMap.IsExteriorStar.apply_map_inr_mem_range_map_inl`: it exchanges `⋀²M` and `⋀²N`.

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

/-- If `⋀ᵏ⁺ˡ M` vanishes, the wedge product of the images of `⋀ᵏ M` and `⋀ˡ M` under a linear map
vanishes. -/
theorem wedge_map_map_eq_zero {P : Type*} [AddCommGroup P] [Module R P] {k l : ℕ}
    [Subsingleton (⋀[R]^(k + l) M)] (f : M →ₗ[R] P) (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    wedge R P k l (map k f x) (map l f y) = 0 := by
  rw [wedge_map_apply, Subsingleton.elim (wedge R M k l x y) 0, map_zero]

/-- If `⋀ⁿ⁺¹ M` vanishes, then `ι (f m) * x = 0` for every `x` in the image of `⋀ⁿ M` under a
linear map `f`. -/
private theorem ι_mul_coe_map_eq_zero {P : Type*} [AddCommGroup P] [Module R P] {n : ℕ}
    [Subsingleton (⋀[R]^(n + 1) M)] (f : M →ₗ[R] P) (m : M) (x : ⋀[R]^n M) :
    _root_.ExteriorAlgebra.ι R (f m) * (map n f x : _root_.ExteriorAlgebra R P) = 0 := by
  have hmem := TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower m x.property
  have h0 : _root_.ExteriorAlgebra.ι R m * (x : _root_.ExteriorAlgebra R M) = 0 :=
    congrArg Subtype.val (Subsingleton.elim (⟨_, hmem⟩ : ⋀[R]^(n + 1) M) 0)
  rw [coe_map, ← _root_.ExteriorAlgebra.map_apply_ι, ← map_mul, h0, map_zero]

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
      ← mul_assoc, ι_mul_coe_map_eq_zero, zero_mul, smul_zero]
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
      mul_assoc, ι_mul_coe_map_eq_zero, mul_zero]
  | add s t hs ht => rw [map_add, Submodule.coe_add, Submodule.coe_add, add_mul, hs, ht, add_zero]

variable [Subsingleton (⋀[R]^3 M)] [Subsingleton (⋀[R]^3 N)]

/-- **The mixed summand wedges to zero against the diagonal summand**: if `⋀³M` and `⋀³N` vanish,
then `x ∧ y = 0` for `x` in the mixed summand and `y` in the diagonal summand of `⋀²(M × N)`. -/
theorem wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag {x y : ⋀[R]^2 (M × N)}
    (hx : x ∈ prodSquareMixed R M N) (hy : y ∈ prodSquareDiag R M N) :
    wedge R (M × N) 2 2 x y = 0 := by
  obtain ⟨t, ht⟩ := (prodSquareMixedEquiv R M N).surjective ⟨x, hx⟩
  obtain rfl := congrArg Subtype.val ht
  obtain ⟨⟨a, b⟩, hab⟩ := (prodSquareDiagEquiv R M N).surjective ⟨y, hy⟩
  obtain rfl := congrArg Subtype.val hab
  apply Subtype.ext
  rw [coe_wedge, coe_prodSquareDiagEquiv_apply, Submodule.coe_add, mul_add,
    coe_prodSquareMixedEquiv_mul_coe_map_inl, coe_prodSquareMixedEquiv_mul_coe_map_inr, add_zero,
    ZeroMemClass.coe_zero]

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

variable [Subsingleton (⋀[R]^3 M)] [Subsingleton (⋀[R]^3 N)] [Module.Free R M] [Module.Free R N]
  (vol : ⋀[R]^(finrank R (M × N)) (M × N) ≃ₗ[R] R) (hkk : 2 + 2 = finrank R (M × N))

omit [Subsingleton (⋀[R]^3 M)] [Subsingleton (⋀[R]^3 N)] [Module.Free R M] [Module.Free R N] in
/-- The wedge pairing vanishes on a pair whose wedge product vanishes. -/
private theorem wedgePairing_eq_zero_of_wedge_eq_zero {x y : ⋀[R]^2 (M × N)}
    (h : wedge R (M × N) 2 2 x y = 0) : wedgePairing vol hkk x y = 0 := by
  rw [LinearMap.compr₂_apply, h, map_zero]

omit [Subsingleton (⋀[R]^3 M)] [Subsingleton (⋀[R]^3 N)] in
/-- An element of `⋀²(M × N)` whose wedge pairing with the mixed summand and with the images of
`⋀²M` and `⋀²N` vanishes is zero, since the three summands span and the pairing is perfect for
the free module `M × N` of rank four. -/
private theorem eq_zero_of_wedgePairing_eq_zero {x : ⋀[R]^2 (M × N)}
    (hW : ∀ y ∈ prodSquareMixed R M N, wedgePairing vol hkk x y = 0)
    (hM : ∀ a, wedgePairing vol hkk x (map 2 (LinearMap.inl R M N) a) = 0)
    (hN : ∀ b, wedgePairing vol hkk x (map 2 (LinearMap.inr R M N) b) = 0) : x = 0 := by
  -- `M × N` is free of positive rank, hence finite, so the wedge pairing is perfect.
  have : Module.Finite R (M × N) := by
    rcases subsingleton_or_nontrivial R with _ | _
    · rw [finrank_subsingleton] at hkk
      omega
    · exact Module.finite_of_finrank_pos (by omega)
  refine (wedgePairing vol hkk).toPerfPair.injective (LinearMap.ext fun y ↦ ?_)
  obtain ⟨c, d, hc, hd, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 isCompl_prodSquareMixed_prodSquareDiag.codisjoint y
  obtain ⟨⟨a, b⟩, hab⟩ := (prodSquareDiagEquiv R M N).surjective ⟨d, hd⟩
  obtain rfl := congrArg Subtype.val hab
  rw [LinearMap.toPerfPair_apply, map_zero, LinearMap.zero_apply, map_add,
    coe_prodSquareDiagEquiv_apply, map_add, hW c hc, hM, hN, add_zero, add_zero]

/-- **The mixed summand is the annihilator of the diagonal summand**: for free `M` and `N`
with vanishing third exterior powers, `x ∈ ⋀²(M × N)` lies in the mixed summand exactly when its
wedge pairing with the diagonal summand vanishes. -/
theorem mem_prodSquareMixed_iff_forall_wedgePairing {x : ⋀[R]^2 (M × N)} :
    x ∈ prodSquareMixed R M N ↔ ∀ y ∈ prodSquareDiag R M N, wedgePairing vol hkk x y = 0 := by
  refine ⟨fun hx y hy ↦ wedgePairing_eq_zero_of_wedge_eq_zero vol hkk
    (wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag hx hy), fun h ↦ ?_⟩
  obtain ⟨c, d, hc, hd, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 isCompl_prodSquareMixed_prodSquareDiag.codisjoint x
  -- The diagonal component `d` pairs to zero with everything.
  have hdc (y : ⋀[R]^2 (M × N)) (hy : y ∈ prodSquareMixed R M N) : wedgePairing vol hkk d y = 0 :=
    wedgePairing_eq_zero_of_wedge_eq_zero vol hkk
      (wedge_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed hd hy)
  have hdd (y : ⋀[R]^2 (M × N)) (hy : y ∈ prodSquareDiag R M N) : wedgePairing vol hkk d y = 0 := by
    have := h y hy
    rwa [map_add, LinearMap.add_apply, wedgePairing_eq_zero_of_wedge_eq_zero vol hkk
      (wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag hc hy), zero_add] at this
  rw [eq_zero_of_wedgePairing_eq_zero vol hkk hdc (fun a ↦ hdd _ (map_inl_mem_prodSquareDiag a))
    (fun b ↦ hdd _ (map_inr_mem_prodSquareDiag b)), add_zero]
  exact hc

/-- **The diagonal summand is the annihilator of the mixed summand**: for free `M` and `N`
with vanishing third exterior powers, `x ∈ ⋀²(M × N)` lies in the diagonal summand exactly when
its wedge pairing with the mixed summand vanishes. -/
theorem mem_prodSquareDiag_iff_forall_wedgePairing {x : ⋀[R]^2 (M × N)} :
    x ∈ prodSquareDiag R M N ↔ ∀ y ∈ prodSquareMixed R M N, wedgePairing vol hkk x y = 0 := by
  refine ⟨fun hx y hy ↦ wedgePairing_eq_zero_of_wedge_eq_zero vol hkk
    (wedge_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed hx hy), fun h ↦ ?_⟩
  obtain ⟨c, d, hc, hd, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 isCompl_prodSquareMixed_prodSquareDiag.codisjoint x
  -- The mixed component `c` pairs to zero with everything.
  have hcd (y : ⋀[R]^2 (M × N)) (hy : y ∈ prodSquareDiag R M N) : wedgePairing vol hkk c y = 0 :=
    wedgePairing_eq_zero_of_wedge_eq_zero vol hkk
      (wedge_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag hc hy)
  have hcc (y : ⋀[R]^2 (M × N)) (hy : y ∈ prodSquareMixed R M N) :
      wedgePairing vol hkk c y = 0 := by
    have := h y hy
    rwa [map_add, LinearMap.add_apply, wedgePairing_eq_zero_of_wedge_eq_zero vol hkk
      (wedge_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed hd hy), add_zero] at this
  rw [eq_zero_of_wedgePairing_eq_zero vol hkk hcc (fun a ↦ hcd _ (map_inl_mem_prodSquareDiag a))
    (fun b ↦ hcd _ (map_inr_mem_prodSquareDiag b)), zero_add]
  exact hd

/-- **The line `⋀²N` is the annihilator of the mixed summand and of `⋀²N`**: for free `M` and
`N` with vanishing third exterior powers, `x ∈ ⋀²(M × N)` lies in the image of `⋀²N` exactly when
its wedge pairing with the mixed summand and with the image of `⋀²N` vanishes. -/
theorem mem_range_map_inr_iff_forall_wedgePairing {x : ⋀[R]^2 (M × N)} :
    x ∈ LinearMap.range (map 2 (LinearMap.inr R M N)) ↔
      (∀ y ∈ prodSquareMixed R M N, wedgePairing vol hkk x y = 0) ∧
        ∀ b, wedgePairing vol hkk x (map 2 (LinearMap.inr R M N) b) = 0 := by
  have : Subsingleton (⋀[R]^(2 + 2) N) := subsingleton_of_le (k := 3) (by norm_num)
  refine ⟨?_, fun ⟨hW, hN⟩ ↦ ?_⟩
  · rintro ⟨b, rfl⟩
    exact ⟨fun y hy ↦ (mem_prodSquareDiag_iff_forall_wedgePairing vol hkk).1
      (map_inr_mem_prodSquareDiag b) y hy, fun b' ↦ wedgePairing_eq_zero_of_wedge_eq_zero vol hkk
        (wedge_map_map_eq_zero _ b b')⟩
  obtain ⟨⟨a, b⟩, hab⟩ := (prodSquareDiagEquiv R M N).surjective
    ⟨x, (mem_prodSquareDiag_iff_forall_wedgePairing vol hkk).2 hW⟩
  have hx : x = map 2 (LinearMap.inl R M N) a + map 2 (LinearMap.inr R M N) b := by
    have hab' : (prodSquareDiagEquiv R M N (a, b) : ⋀[R]^2 (M × N)) = x := congrArg Subtype.val hab
    rw [← hab', coe_prodSquareDiagEquiv_apply]
  -- The `⋀²M`-component `⋀²inl a` pairs to zero with everything.
  have : Subsingleton (⋀[R]^(2 + 2) M) := subsingleton_of_le (k := 3) (by norm_num)
  have ha : map 2 (LinearMap.inl R M N) a = 0 := by
    refine eq_zero_of_wedgePairing_eq_zero vol hkk (fun y hy ↦
      (mem_prodSquareDiag_iff_forall_wedgePairing vol hkk).1 (map_inl_mem_prodSquareDiag a) y hy)
      (fun a' ↦ wedgePairing_eq_zero_of_wedge_eq_zero vol hkk (wedge_map_map_eq_zero _ a a'))
      fun b' ↦ ?_
    have := hN b'
    rwa [hx, map_add, LinearMap.add_apply, wedgePairing_eq_zero_of_wedge_eq_zero vol hkk
      (wedge_map_map_eq_zero _ b b'), add_zero] at this
  rw [hx, ha, zero_add]
  exact LinearMap.mem_range_self _ b

/-- **The line `⋀²M` is the annihilator of the mixed summand and of `⋀²M`**: for free `M` and
`N` with vanishing third exterior powers, `x ∈ ⋀²(M × N)` lies in the image of `⋀²M` exactly when
its wedge pairing with the mixed summand and with the image of `⋀²M` vanishes. -/
theorem mem_range_map_inl_iff_forall_wedgePairing {x : ⋀[R]^2 (M × N)} :
    x ∈ LinearMap.range (map 2 (LinearMap.inl R M N)) ↔
      (∀ y ∈ prodSquareMixed R M N, wedgePairing vol hkk x y = 0) ∧
        ∀ a, wedgePairing vol hkk x (map 2 (LinearMap.inl R M N) a) = 0 := by
  have : Subsingleton (⋀[R]^(2 + 2) M) := subsingleton_of_le (k := 3) (by norm_num)
  refine ⟨?_, fun ⟨hW, hM⟩ ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    exact ⟨fun y hy ↦ (mem_prodSquareDiag_iff_forall_wedgePairing vol hkk).1
      (map_inl_mem_prodSquareDiag a) y hy, fun a' ↦ wedgePairing_eq_zero_of_wedge_eq_zero vol hkk
        (wedge_map_map_eq_zero _ a a')⟩
  obtain ⟨⟨a, b⟩, hab⟩ := (prodSquareDiagEquiv R M N).surjective
    ⟨x, (mem_prodSquareDiag_iff_forall_wedgePairing vol hkk).2 hW⟩
  have hx : x = map 2 (LinearMap.inl R M N) a + map 2 (LinearMap.inr R M N) b := by
    have hab' : (prodSquareDiagEquiv R M N (a, b) : ⋀[R]^2 (M × N)) = x := congrArg Subtype.val hab
    rw [← hab', coe_prodSquareDiagEquiv_apply]
  -- The `⋀²N`-component `⋀²inr b` pairs to zero with everything.
  have : Subsingleton (⋀[R]^(2 + 2) N) := subsingleton_of_le (k := 3) (by norm_num)
  have hb : map 2 (LinearMap.inr R M N) b = 0 := by
    refine eq_zero_of_wedgePairing_eq_zero vol hkk (fun y hy ↦
      (mem_prodSquareDiag_iff_forall_wedgePairing vol hkk).1 (map_inr_mem_prodSquareDiag b) y hy)
      (fun a' ↦ ?_)
      fun b' ↦ wedgePairing_eq_zero_of_wedge_eq_zero vol hkk (wedge_map_map_eq_zero _ b b')
    have := hM a'
    rwa [hx, map_add, LinearMap.add_apply, wedgePairing_eq_zero_of_wedge_eq_zero vol hkk
      (wedge_map_map_eq_zero _ a a'), zero_add] at this
  rw [hx, hb, add_zero]
  exact LinearMap.mem_range_self _ a

end Annihilator

end TauCeti.exteriorPower

/-! ### The Gram form of an orthogonal sum -/

namespace LinearMap

open TauCeti.exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {σ : R →+* R} {H : M × N →ₛₗ[σ] M × N →ₗ[R] R}

/-- A `σ`-sesquilinear form on `⋀²(M × N)` vanishes on the images of `f` and `g` once it vanishes
on the images of spanning sets. -/
private theorem apply_eq_zero_of_span_eq_top {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] (B : ⋀[R]^2 (M × N) →ₛₗ[σ] ⋀[R]^2 (M × N) →ₗ[R] R)
    (f : V₁ →ₗ[R] ⋀[R]^2 (M × N)) (g : V₂ →ₗ[R] ⋀[R]^2 (M × N)) {S₁ : Set V₁} {S₂ : Set V₂}
    (hS₁ : Submodule.span R S₁ = ⊤) (hS₂ : Submodule.span R S₂ = ⊤)
    (h : ∀ x ∈ S₁, ∀ y ∈ S₂, B (f x) (g y) = 0) (x : V₁) (y : V₂) : B (f x) (g y) = 0 := by
  have : (B.comp f).compl₂ g = 0 :=
    ext_on hS₁ fun x hx ↦ ext_on hS₂ fun y hy ↦ h x hx y hy
  exact congr_fun₂ this x y

variable (h₁ : ∀ m n, H (m, 0) (0, n) = 0) (h₂ : ∀ m n, H (0, n) (m, 0) = 0)
include h₁ h₂

omit h₂ in
/-- **`⋀²M ⊥ ⋀²N`**: if `M` and `N` are orthogonal for `H` on `M × N`, the Gram form of `H` on
`⋀²(M × N)` pairs the image of `⋀²M` with that of `⋀²N` to zero. -/
theorem sesqExteriorPower_map_inl_map_inr (a : ⋀[R]^2 M) (b : ⋀[R]^2 N) :
    H.sesqExteriorPower 2 (map 2 (LinearMap.inl R M N) a) (map 2 (LinearMap.inr R M N) b) = 0 :=
  apply_eq_zero_of_span_eq_top _ _ _ (ιMulti_span R 2 M) (ιMulti_span R 2 N) (by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    simp [map_apply_ιMulti, Matrix.det_fin_two, h₁]) a b

omit h₁ in
/-- **`⋀²N ⊥ ⋀²M`**: if `M` and `N` are orthogonal for `H` on `M × N`, the Gram form of `H` on
`⋀²(M × N)` pairs the image of `⋀²N` with that of `⋀²M` to zero. -/
theorem sesqExteriorPower_map_inr_map_inl (b : ⋀[R]^2 N) (a : ⋀[R]^2 M) :
    H.sesqExteriorPower 2 (map 2 (LinearMap.inr R M N) b) (map 2 (LinearMap.inl R M N) a) = 0 :=
  apply_eq_zero_of_span_eq_top _ _ _ (ιMulti_span R 2 N) (ιMulti_span R 2 M) (by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    simp [map_apply_ιMulti, Matrix.det_fin_two, h₂]) b a

/-- **`W ⊥ W₀`**: if `M` and `N` are orthogonal for `H` on `M × N`, the Gram form of `H` on
`⋀²(M × N)` pairs the mixed summand with the diagonal summand to zero. -/
theorem sesqExteriorPower_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag
    {x y : ⋀[R]^2 (M × N)} (hx : x ∈ prodSquareMixed R M N) (hy : y ∈ prodSquareDiag R M N) :
    H.sesqExteriorPower 2 x y = 0 := by
  obtain ⟨t, ht⟩ := (prodSquareMixedEquiv R M N).surjective ⟨x, hx⟩
  obtain rfl := congrArg Subtype.val ht
  obtain ⟨⟨a, b⟩, hab⟩ := (prodSquareDiagEquiv R M N).surjective ⟨y, hy⟩
  obtain rfl := congrArg Subtype.val hab
  have hM : H.sesqExteriorPower 2 (prodSquareMixedEquiv R M N t) (map 2 (LinearMap.inl R M N) a) =
      0 :=
    apply_eq_zero_of_span_eq_top _
      ((prodSquareMixed R M N).subtype ∘ₗ (prodSquareMixedEquiv R M N).toLinearMap) _
      (TensorProduct.span_tmul_eq_top R M N) (ιMulti_span R 2 M) (by
        rintro _ ⟨m, n, rfl⟩ _ ⟨v, rfl⟩
        simp [map_apply_ιMulti, Matrix.det_fin_two, h₂]) t a
  have hN : H.sesqExteriorPower 2 (prodSquareMixedEquiv R M N t) (map 2 (LinearMap.inr R M N) b) =
      0 :=
    apply_eq_zero_of_span_eq_top _
      ((prodSquareMixed R M N).subtype ∘ₗ (prodSquareMixedEquiv R M N).toLinearMap) _
      (TensorProduct.span_tmul_eq_top R M N) (ιMulti_span R 2 N) (by
        rintro _ ⟨m, n, rfl⟩ _ ⟨v, rfl⟩
        simp [map_apply_ιMulti, Matrix.det_fin_two, h₁]) t b
  rw [coe_prodSquareDiagEquiv_apply, map_add, hM, hN, add_zero]

/-- **`W₀ ⊥ W`**: if `M` and `N` are orthogonal for `H` on `M × N`, the Gram form of `H` on
`⋀²(M × N)` pairs the diagonal summand with the mixed summand to zero. -/
theorem sesqExteriorPower_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed
    {x y : ⋀[R]^2 (M × N)} (hx : x ∈ prodSquareDiag R M N) (hy : y ∈ prodSquareMixed R M N) :
    H.sesqExteriorPower 2 x y = 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := (prodSquareDiagEquiv R M N).surjective ⟨x, hx⟩
  obtain rfl := congrArg Subtype.val hab
  obtain ⟨t, ht⟩ := (prodSquareMixedEquiv R M N).surjective ⟨y, hy⟩
  obtain rfl := congrArg Subtype.val ht
  have hM : H.sesqExteriorPower 2 (map 2 (LinearMap.inl R M N) a) (prodSquareMixedEquiv R M N t) =
      0 :=
    apply_eq_zero_of_span_eq_top _ _
      ((prodSquareMixed R M N).subtype ∘ₗ (prodSquareMixedEquiv R M N).toLinearMap)
      (ιMulti_span R 2 M) (TensorProduct.span_tmul_eq_top R M N) (by
        rintro _ ⟨v, rfl⟩ _ ⟨m, n, rfl⟩
        simp [map_apply_ιMulti, Matrix.det_fin_two, h₁]) a t
  have hN : H.sesqExteriorPower 2 (map 2 (LinearMap.inr R M N) b) (prodSquareMixedEquiv R M N t) =
      0 :=
    apply_eq_zero_of_span_eq_top _ _
      ((prodSquareMixed R M N).subtype ∘ₗ (prodSquareMixedEquiv R M N).toLinearMap)
      (ιMulti_span R 2 N) (TensorProduct.span_tmul_eq_top R M N) (by
        rintro _ ⟨v, rfl⟩ _ ⟨m, n, rfl⟩
        simp [map_apply_ιMulti, Matrix.det_fin_two, h₂]) b t
  rw [coe_prodSquareDiagEquiv_apply, map_add, LinearMap.add_apply, hM, hN, add_zero]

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

/-- **The exterior operator exchanges `⋀²M` and `⋀²N`**: if `M` and `N` are free with vanishing
`⋀³` (for instance of rank two) and orthogonal for `H` on `M × N`, the exterior operator `L` of
`H` on `⋀²(M × N)` maps the image of `⋀²M` into the image of `⋀²N`. -/
theorem IsExteriorStar.apply_map_inl_mem_range_map_inr (hL : IsExteriorStar H vol hkk L)
    (a : ⋀[R]^2 M) :
    L (map 2 (LinearMap.inl R M N) a) ∈ LinearMap.range (map 2 (LinearMap.inr R M N)) := by
  refine (mem_range_map_inr_iff_forall_wedgePairing vol hkk).2 ⟨fun y hy ↦ ?_, fun b ↦ ?_⟩
  · rw [isExteriorStar_iff.1 hL]
    exact sesqExteriorPower_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed h₁ h₂
      (map_inl_mem_prodSquareDiag a) hy
  · rw [isExteriorStar_iff.1 hL]
    exact sesqExteriorPower_map_inl_map_inr h₁ a b

/-- **The exterior operator exchanges `⋀²N` and `⋀²M`**: if `M` and `N` are free with vanishing
`⋀³` (for instance of rank two) and orthogonal for `H` on `M × N`, the exterior operator `L` of
`H` on `⋀²(M × N)` maps the image of `⋀²N` into the image of `⋀²M`. -/
theorem IsExteriorStar.apply_map_inr_mem_range_map_inl (hL : IsExteriorStar H vol hkk L)
    (b : ⋀[R]^2 N) :
    L (map 2 (LinearMap.inr R M N) b) ∈ LinearMap.range (map 2 (LinearMap.inl R M N)) := by
  refine (mem_range_map_inl_iff_forall_wedgePairing vol hkk).2 ⟨fun y hy ↦ ?_, fun a ↦ ?_⟩
  · rw [isExteriorStar_iff.1 hL]
    exact sesqExteriorPower_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed h₁ h₂
      (map_inr_mem_prodSquareDiag b) hy
  · rw [isExteriorStar_iff.1 hL]
    exact sesqExteriorPower_map_inr_map_inl h₂ b a

end LinearMap
