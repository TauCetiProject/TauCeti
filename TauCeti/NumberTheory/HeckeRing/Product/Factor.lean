/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.AntiInvolution
public import TauCeti.NumberTheory.HeckeRing.NormalSubgroup
public import TauCeti.NumberTheory.HeckeRing.Product.Prod

import TauCeti.Algebra.Polynomial.Laurent.MonoidAlgebra
import TauCeti.NumberTheory.HeckeRing.Map.MulEquiv
import TauCeti.RingTheory.TensorProduct.MonoidAlgebra

/-!
# The Hecke ring of a factor inside the Hecke ring of a product

Let `(G, H)` and `(G', H')` be Hecke pairs of whole groups. The Hecke ring of `(G, H)` is a
subalgebra of the Hecke ring of `(G × G', H × H')`, by `[H g H] ↦ [(H × H') (g, 1) (H × H')]`. Its
image consists of the functions supported on `G × H'`, and the inverse isomorphism is restriction of
functions to `G`.

If the coefficient semiring is nontrivial and some `g' ∉ H'` normalizes `H'`, then restriction of
functions to `G` is not multiplicative on the whole Hecke ring of the product: the double cosets of
`(1, g')` and `(1, g'⁻¹)` restrict to `0`, while their product `1` restricts to `1`. So comparisons
of the two Hecke rings go through the subalgebra.

If `H'` is normal in `G'`, then the Hecke ring of the product is the group algebra of `G' ⧸ H'` over
the Hecke ring of `(G, H)`, the double coset of `(g, g')` corresponding to `[H g H]` times the class
of `g'`. If `H'` is the kernel of a surjection `v : G' → ℤ`, this is the Laurent polynomial algebra
over the Hecke ring of `(G, H)`, with `[H g H] T ^ v(g')` for the double coset of `(g, g')`.

This is the structure of the spherical Hecke ring of a similitude group `G × ℚ_qˣ` at a split prime
`q`: the subalgebra is that of functions supported on elements of unit similitude.

## Main definitions

* `HeckeCosetModule.inlAlgHom`: the Hecke ring of a factor, in the Hecke ring of the product.
* `HeckeCosetModule.leftFactor`: its image.
* `HeckeCosetModule.leftFactorAlgEquiv`: restriction of functions, an isomorphism from the image to
  the Hecke ring of the factor.
* `HeckeCosetModule.inlAlgHomOfMulEquiv`: the Hecke ring of a factor, in the Hecke ring of a group
  with an isomorphism to the product.
* `HeckeCosetModule.prodQuotientAlgEquiv`: the Hecke ring of a product whose second factor is a
  normal subgroup, as a group algebra over the Hecke ring of the first factor.
* `HeckeCosetModule.prodLaurentAlgEquiv`: the Laurent presentation of the Hecke ring of a product
  whose second factor is the kernel of a surjection to `ℤ`.

## Main results

* `HeckeCosetModule.mem_leftFactor_iff`: the image is the set of functions supported on `G × H'`.
* `HeckeCosetModule.mem_range_inlAlgHomOfMulEquiv_iff`: the same for a group with an isomorphism to
  the product.
* `HeckeCosetModule.single_mk_mem_leftFactor_iff`: a nonzero multiple of the double coset of
  `(g, g')` lies in the image exactly when `g' ∈ H'`.
* `HeckeCosetModule.single_mk_apply_mk_of_notMem_of_mem`: the double coset of `(x, x')` with
  `x' ∉ H'` vanishes on `G × H'`; in particular it restricts to `0`.
* `HeckeCosetModule.coeff_prodQuotientAlgEquiv_apply_mk`,
  `HeckeCosetModule.coeff_prodLaurentAlgEquiv_apply_mk`: the coefficients of the two presentations.
* `HeckeCosetModule.heckeLinearEquiv_inv_inlAlgHom`,
  `HeckeCosetModule.heckeLinearEquiv_inv_mem_leftFactor_iff`,
  `HeckeCosetModule.leftFactorAlgEquiv_heckeLinearEquiv_inv`: the involution induced by
  inversion preserves the image and commutes with restriction.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open DoubleCoset Subgroup
open scoped HeckeCosetModule LaurentPolynomial TensorProduct

namespace HeckeCosetModule

variable {G G' : Type*} [Group G] [Group G'] {H : Subgroup G} {H' : Subgroup G'}
  (R : Type*) [CommSemiring R] [IsHeckeTriple (⊤ : Submonoid G) H H]
  [IsHeckeTriple (⊤ : Submonoid G') H' H']

omit [IsHeckeTriple (⊤ : Submonoid G) H H] [IsHeckeTriple (⊤ : Submonoid G') H' H'] in
/-- **The double coset of `(x, x')` with `x' ∉ H'` vanishes at `(g, g')` for `g' ∈ H'`.** At
`g' = 1` this says that it restricts to `0` on the first factor. If `R` is nontrivial and some
`x' ∉ H'` normalizes `H'`, then restriction of functions is not multiplicative on the whole Hecke
ring of the product: the double cosets of `(1, x')` and `(1, x'⁻¹)` restrict to `0`, while their
product `1` restricts to `1`. -/
theorem single_mk_apply_mk_of_notMem_of_mem {Δ : Submonoid (G × G')} {H₁ H₂ : Subgroup G}
    {x g : Δ} (hx : x.val.2 ∉ H') (hg : g.val.2 ∈ H') (a : R) :
    single R (HeckeCoset.mk (H₁.prod H') (H₂.prod H') x) a
      (HeckeCoset.mk (H₁.prod H') (H₂.prod H') g) = 0 := by
  classical
  rw [single_apply, ite_eq_right fun h ↦ hx ((HeckeCoset.snd_mem_iff_of_mk_eq_mk h).mpr hg)]

variable (H') in
/-- **The Hecke ring of a factor maps to the Hecke ring of the product**, by
`[H g H] ↦ [(H × H') (g, 1) (H × H')]`. As functions, this is extension by zero from `G × H'` of
the `H'`-invariant extension. -/
noncomputable def inlAlgHom :
    𝕋 (⊤ : Submonoid G) H R →ₐ[R] 𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R :=
  (tensorTopAlgEquiv (H := H) (H' := H') R).toAlgHom.comp Algebra.TensorProduct.includeLeft

/-- `inlAlgHom H' R f` is the image of `f ⊗ 1` in the Hecke ring of the product. -/
theorem inlAlgHom_eq_tensorTopAlgEquiv (f : 𝕋 (⊤ : Submonoid G) H R) :
    inlAlgHom H' R f = tensorTopAlgEquiv R (f ⊗ₜ 1) :=
  (rfl)

/-- `inlAlgHom` sends the double coset of `g` to that of `(g, 1)`. -/
@[simp]
theorem inlAlgHom_single_mk (g : (⊤ : Submonoid G)) (a : R) :
    inlAlgHom H' R (single R (HeckeCoset.mk H H g) a) =
      single R (HeckeCoset.mk (H.prod H') (H.prod H') ⟨(g, 1), Submonoid.mem_top _⟩) a := by
  rw [inlAlgHom_eq_tensorTopAlgEquiv, one_def, HeckeCoset.one_def,
    tensorTopAlgEquiv_single_mk_tmul_single_mk, _root_.mul_one]

/-- The value of `inlAlgHom H' R f` at `(g, g')` with `g' ∈ H'` is the value of `f` at `g`. -/
@[simp]
theorem inlAlgHom_apply_mk_of_mem (f : 𝕋 (⊤ : Submonoid G) H R) {g : (⊤ : Submonoid (G × G'))}
    (hg : g.val.2 ∈ H') :
    inlAlgHom H' R f (HeckeCoset.mk (H.prod H') (H.prod H') g) =
      f (HeckeCoset.mk H H ⟨g.val.1, Submonoid.mem_top _⟩) := by
  rw [inlAlgHom_eq_tensorTopAlgEquiv, tensorTopAlgEquiv_tmul_apply_mk, one_apply_mk,
    Set.indicator_of_mem hg, Pi.one_apply, _root_.mul_one]

/-- The value of `inlAlgHom H' R f` at `(g, g')` with `g' ∉ H'` is zero. -/
@[simp]
theorem inlAlgHom_apply_mk_of_notMem (f : 𝕋 (⊤ : Submonoid G) H R)
    {g : (⊤ : Submonoid (G × G'))} (hg : g.val.2 ∉ H') :
    inlAlgHom H' R f (HeckeCoset.mk (H.prod H') (H.prod H') g) = 0 := by
  classical
  induction f using HeckeCosetModule.induction_linear with
  | h0 => rw [map_zero, zero_apply]
  | hadd _ _ ih₁ ih₂ => rw [map_add, add_apply, ih₁, ih₂, _root_.add_zero]
  | hsingle D a =>
  induction D using HeckeCoset.induction with | h x =>
  rw [inlAlgHom_single_mk, single_apply, ite_eq_right fun h ↦
    hg ((HeckeCoset.snd_mem_iff_of_mk_eq_mk h).mp (one_mem H'))]

/-- The Hecke ring of a factor embeds in the Hecke ring of the product. -/
theorem inlAlgHom_injective :
    Function.Injective (inlAlgHom H' R : 𝕋 (⊤ : Submonoid G) H R →ₐ[R] _) := fun f f' h ↦ by
  ext D
  induction D using HeckeCoset.induction with | h g =>
  have hg := DFunLike.congr_fun h
    (HeckeCoset.mk (H.prod H') (H.prod H') ⟨(g, 1), Submonoid.mem_top _⟩)
  rwa [inlAlgHom_apply_mk_of_mem R f (one_mem H'), inlAlgHom_apply_mk_of_mem R f' (one_mem H')]
    at hg

variable (H H') in
/-- **The Hecke ring of a factor as a subalgebra of the Hecke ring of the product.** It is the
algebra of functions supported on `G × H'` (`mem_leftFactor_iff`). -/
noncomputable def leftFactor : Subalgebra R (𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R) :=
  (inlAlgHom H' R : 𝕋 (⊤ : Submonoid G) H R →ₐ[R] _).range

/-- The range of `inlAlgHom` is `leftFactor`. -/
theorem range_inlAlgHom :
    (inlAlgHom H' R : 𝕋 (⊤ : Submonoid G) H R →ₐ[R] _).range = leftFactor H H' R :=
  (rfl)

/-- The image of the Hecke ring of a factor lies in `leftFactor`. -/
@[simp]
theorem inlAlgHom_mem_leftFactor (f : 𝕋 (⊤ : Submonoid G) H R) :
    inlAlgHom H' R f ∈ leftFactor H H' R :=
  AlgHom.mem_range_self _ f

/-- **The image of the Hecke ring of a factor is characterized by support**: it consists of the
functions on `G × G'` that vanish outside `G × H'`. In particular those functions are closed under
convolution. -/
theorem mem_leftFactor_iff {F : 𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R} :
    F ∈ leftFactor H H' R ↔ ∀ g : (⊤ : Submonoid (G × G')), g.val.2 ∉ H' →
      F (HeckeCoset.mk (H.prod H') (H.prod H') g) = 0 := by
  refine ⟨?_, fun hF ↦ ?_⟩
  · rintro ⟨f, rfl⟩ g hg
    exact inlAlgHom_apply_mk_of_notMem R f hg
  -- `F` is a sum of basis elements in its support, each of which is in the image
  · rw [← sum_single R F, sum_def]
    refine sum_mem fun D hD ↦ ?_
    induction D using HeckeCoset.induction with | h g =>
    have hg : g.val.2 ∈ H' := not_not.mp fun h ↦ mem_support_iff.mp hD (hF g h)
    have hmk : HeckeCoset.mk (H.prod H') (H.prod H') g =
        HeckeCoset.mk (H.prod H') (H.prod H') ⟨(g.val.1, 1), Submonoid.mem_top _⟩ :=
      HeckeCoset.mk_eq_mk_of_mem (mem_doubleCoset.mpr
        ⟨1, one_mem _, (1, g.val.2), ⟨one_mem H, hg⟩, by simp⟩)
    rw [hmk]
    exact ⟨single R (HeckeCoset.mk H H ⟨g.val.1, Submonoid.mem_top _⟩) _,
      inlAlgHom_single_mk R _ _⟩

/-- **A nonzero multiple of the double coset of `(g, g')` lies in the Hecke ring of the first factor
exactly when `g' ∈ H'`.** -/
theorem single_mk_mem_leftFactor_iff {g : (⊤ : Submonoid (G × G'))} {a : R} (ha : a ≠ 0) :
    single R (HeckeCoset.mk (H.prod H') (H.prod H') g) a ∈ leftFactor H H' R ↔ g.val.2 ∈ H' := by
  classical
  rw [mem_leftFactor_iff]
  refine ⟨fun h ↦ not_not.mp fun hg ↦ ha (by simpa using h g hg), fun hg x hx ↦ ?_⟩
  rw [single_apply, ite_eq_right fun h ↦ hx ((HeckeCoset.snd_mem_iff_of_mk_eq_mk h).mp hg)]

variable (H H') in
/-- **Restriction of functions to a factor is an isomorphism of algebras** from the functions on
`G × G'` supported on `G × H'` onto the Hecke ring of `(G, H)`. Its inverse is `inlAlgHom`. -/
noncomputable def leftFactorAlgEquiv : leftFactor H H' R ≃ₐ[R] 𝕋 (⊤ : Submonoid G) H R :=
  (AlgEquiv.ofInjective (inlAlgHom H' R) (inlAlgHom_injective R)).symm

/-- The inverse of `leftFactorAlgEquiv` is `inlAlgHom`. -/
@[simp]
theorem coe_leftFactorAlgEquiv_symm_apply (f : 𝕋 (⊤ : Submonoid G) H R) :
    ((leftFactorAlgEquiv H H' R).symm f : 𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R) =
      inlAlgHom H' R f :=
  (rfl)

/-- `inlAlgHom` recovers an element of `leftFactor` from its restriction. -/
@[simp]
theorem inlAlgHom_leftFactorAlgEquiv (F : leftFactor H H' R) :
    inlAlgHom H' R (leftFactorAlgEquiv H H' R F) = F := by
  rw [← coe_leftFactorAlgEquiv_symm_apply, AlgEquiv.symm_apply_apply]

/-- **`leftFactorAlgEquiv` is restriction of functions**: its value at `g` is the value at
`(g, 1)`. -/
@[simp]
theorem leftFactorAlgEquiv_apply_mk (F : leftFactor H H' R) (g : (⊤ : Submonoid G)) :
    leftFactorAlgEquiv H H' R F (HeckeCoset.mk H H g) =
      (F : 𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R)
        (HeckeCoset.mk (H.prod H') (H.prod H') ⟨(g, 1), Submonoid.mem_top _⟩) := by
  conv_rhs => rw [← inlAlgHom_leftFactorAlgEquiv R F, inlAlgHom_apply_mk_of_mem R _ (one_mem H')]

section MulEquiv

variable {K : Type*} [Group K] {U : Subgroup K} [IsHeckeTriple (⊤ : Submonoid K) U U]
  (e : K ≃* G × G') (hU : ∀ x, e x ∈ H.prod H' ↔ x ∈ U)

/-- **The Hecke ring of a factor, in the Hecke ring of a group that is split as a product.** If
`e : K ≃* G × G'` carries `U` to `H × H'`, this sends the double coset of `g` to that of
`e.symm (g, 1)`. As functions, it is extension by zero from the elements `x` of `K` for which the
second component of `e x` lies in `H'`. -/
noncomputable def inlAlgHomOfMulEquiv :
    𝕋 (⊤ : Submonoid G) H R →ₐ[R] 𝕋 (⊤ : Submonoid K) U R :=
  (mapMulEquiv (Δ := ⊤) (Δ' := ⊤) R e (by simp) hU).symm.toAlgHom.comp (inlAlgHom H' R)

private theorem mapMulEquiv_inlAlgHomOfMulEquiv (f : 𝕋 (⊤ : Submonoid G) H R) :
    mapMulEquiv R e (by simp) hU (inlAlgHomOfMulEquiv R e hU f) = inlAlgHom H' R f :=
  (mapMulEquiv (Δ := ⊤) (Δ' := ⊤) R e (by simp) hU).apply_symm_apply _

/-- `inlAlgHomOfMulEquiv` sends the double coset of `g` to that of `e.symm (g, 1)`. -/
@[simp]
theorem inlAlgHomOfMulEquiv_single_mk (g : (⊤ : Submonoid G)) (a : R) :
    inlAlgHomOfMulEquiv R e hU (single R (HeckeCoset.mk H H g) a) =
      single R (HeckeCoset.mk U U ⟨e.symm (g, 1), Submonoid.mem_top _⟩) a := by
  apply (mapMulEquiv (Δ := ⊤) (Δ' := ⊤) R e (by simp) hU).injective
  rw [mapMulEquiv_inlAlgHomOfMulEquiv, inlAlgHom_single_mk, mapMulEquiv_single_mk]
  exact congrArg (single R · a) (HeckeCoset.mk_congr_val (e.apply_symm_apply _).symm)

/-- The value of `inlAlgHomOfMulEquiv R e hU f` at `x`, when the second component of `e x` lies in
`H'`, is the value of `f` at the first component of `e x`. -/
@[simp]
theorem inlAlgHomOfMulEquiv_apply_mk_of_mem (f : 𝕋 (⊤ : Submonoid G) H R)
    {x : (⊤ : Submonoid K)} (hx : (e x).2 ∈ H') :
    inlAlgHomOfMulEquiv R e hU f (HeckeCoset.mk U U x) =
      f (HeckeCoset.mk H H ⟨(e x).1, Submonoid.mem_top _⟩) := by
  rw [← mapMulEquiv_apply_mk (Δ := ⊤) (Δ' := ⊤) R e (by simp) hU, mapMulEquiv_inlAlgHomOfMulEquiv,
    inlAlgHom_apply_mk_of_mem R f hx]

/-- The value of `inlAlgHomOfMulEquiv R e hU f` at `x` is zero when the second component of `e x`
does not lie in `H'`. -/
@[simp]
theorem inlAlgHomOfMulEquiv_apply_mk_of_notMem (f : 𝕋 (⊤ : Submonoid G) H R)
    {x : (⊤ : Submonoid K)} (hx : (e x).2 ∉ H') :
    inlAlgHomOfMulEquiv R e hU f (HeckeCoset.mk U U x) = 0 := by
  rw [← mapMulEquiv_apply_mk (Δ := ⊤) (Δ' := ⊤) R e (by simp) hU, mapMulEquiv_inlAlgHomOfMulEquiv,
    inlAlgHom_apply_mk_of_notMem R f hx]

/-- The Hecke ring of a factor embeds in that of a group that is split as a product. -/
theorem inlAlgHomOfMulEquiv_injective : Function.Injective (inlAlgHomOfMulEquiv R e hU) :=
  (mapMulEquiv (Δ := ⊤) (Δ' := ⊤) R e (by simp) hU).symm.injective.comp (inlAlgHom_injective R)

/-- **The image of `inlAlgHomOfMulEquiv` is characterized by support**: it consists of the functions
that vanish at every `x` for which the second component of `e x` does not lie in `H'`. -/
theorem mem_range_inlAlgHomOfMulEquiv_iff {F : 𝕋 (⊤ : Submonoid K) U R} :
    F ∈ (inlAlgHomOfMulEquiv R e hU).range ↔
      ∀ x : (⊤ : Submonoid K), (e x).2 ∉ H' → F (HeckeCoset.mk U U x) = 0 := by
  refine ⟨?_, fun hF ↦ ?_⟩
  · rintro ⟨f, rfl⟩ x hx
    exact inlAlgHomOfMulEquiv_apply_mk_of_notMem R e hU f hx
  · obtain ⟨f, hf⟩ : mapMulEquiv R e (by simp) hU F ∈ leftFactor H H' R :=
      (mem_leftFactor_iff R).mpr fun g hg ↦ by
        rw [mapMulEquiv_apply_mk_symm]
        exact hF _ (by rwa [e.apply_symm_apply])
    exact ⟨f, (mapMulEquiv (Δ := ⊤) (Δ' := ⊤) R e (by simp) hU).injective
      ((mapMulEquiv_inlAlgHomOfMulEquiv R e hU f).trans hf)⟩

end MulEquiv

section Inversion

open HeckeAntiInvolution hiding inv

/-- **Inversion on the Hecke ring of a product is inversion on each factor.** -/
theorem heckeLinearEquiv_inv_tensorTopAlgEquiv_tmul (f : 𝕋 (⊤ : Submonoid G) H R)
    (f' : 𝕋 (⊤ : Submonoid G') H' R) :
    (HeckeAntiInvolution.inv (H.prod H')).heckeLinearEquiv R (tensorTopAlgEquiv R (f ⊗ₜ f')) =
      tensorTopAlgEquiv R ((HeckeAntiInvolution.inv H).heckeLinearEquiv R f ⊗ₜ
        (HeckeAntiInvolution.inv H').heckeLinearEquiv R f') := by
  ext D
  induction D using HeckeCoset.induction with | h g =>
  simp only [heckeLinearEquiv_apply, onHeckeCoset_mk, tensorTopAlgEquiv_tmul_apply_mk, inv_bar,
    Prod.fst_inv, Prod.snd_inv]

/-- The embedding of the Hecke ring of a factor commutes with inversion. -/
@[simp]
theorem heckeLinearEquiv_inv_inlAlgHom (f : 𝕋 (⊤ : Submonoid G) H R) :
    (HeckeAntiInvolution.inv (H.prod H')).heckeLinearEquiv R (inlAlgHom H' R f) =
      inlAlgHom H' R ((HeckeAntiInvolution.inv H).heckeLinearEquiv R f) := by
  rw [inlAlgHom_eq_tensorTopAlgEquiv, heckeLinearEquiv_inv_tensorTopAlgEquiv_tmul,
    heckeLinearEquiv_one, inlAlgHom_eq_tensorTopAlgEquiv]

/-- **Inversion preserves the Hecke ring of a factor.** -/
@[simp]
theorem heckeLinearEquiv_inv_mem_leftFactor_iff {F : 𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R} :
    (HeckeAntiInvolution.inv (H.prod H')).heckeLinearEquiv R F ∈ leftFactor H H' R ↔
      F ∈ leftFactor H H' R := by
  have h (F : 𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R) (hF : F ∈ leftFactor H H' R) :
      (HeckeAntiInvolution.inv (H.prod H')).heckeLinearEquiv R F ∈ leftFactor H H' R := by
    obtain ⟨f, rfl⟩ := hF
    exact ⟨_, (heckeLinearEquiv_inv_inlAlgHom R f).symm⟩
  exact ⟨fun hF ↦ by simpa using h _ hF, h F⟩

/-- **Restriction to a factor commutes with inversion.** -/
theorem leftFactorAlgEquiv_heckeLinearEquiv_inv (F : leftFactor H H' R) :
    leftFactorAlgEquiv H H' R
        ⟨(HeckeAntiInvolution.inv (H.prod H')).heckeLinearEquiv R F,
          (heckeLinearEquiv_inv_mem_leftFactor_iff R).mpr F.property⟩ =
      (HeckeAntiInvolution.inv H).heckeLinearEquiv R (leftFactorAlgEquiv H H' R F) := by
  refine inlAlgHom_injective (H' := H') R ?_
  rw [inlAlgHom_leftFactorAlgEquiv, ← heckeLinearEquiv_inv_inlAlgHom, inlAlgHom_leftFactorAlgEquiv]

end Inversion

section Quotient

variable [H'.Normal]

/-- **The Hecke ring of a product with a normal second factor.** If `H'` is normal in `G'`, then the
Hecke ring of `H × H'` in `G × G'` is the group algebra of `G' ⧸ H'` over the Hecke ring of `H` in
`G`, the double coset of `(g, g')` corresponding to `[H g H]` times the class of `g'`. The
coefficients need not commute. -/
noncomputable def prodQuotientAlgEquiv :
    𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R ≃ₐ[R]
      MonoidAlgebra (𝕋 (⊤ : Submonoid G) H R) (G' ⧸ H') :=
  (tensorTopAlgEquiv (H := H) (H' := H') R).symm.trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl (quotientAlgEquiv H' R)).trans
      (MonoidAlgebra.tensorCommAlgEquiv R _ _)

private theorem prodQuotientAlgEquiv_tensorTopAlgEquiv_tmul (f : 𝕋 (⊤ : Submonoid G) H R)
    (f' : 𝕋 (⊤ : Submonoid G') H' R) :
    prodQuotientAlgEquiv R (tensorTopAlgEquiv R (f ⊗ₜ f')) =
      f • MonoidAlgebra.mapAlgHom (G' ⧸ H') (Algebra.ofId R _) (quotientAlgEquiv H' R f') := by
  simp [prodQuotientAlgEquiv, MonoidAlgebra.tensorCommAlgEquiv_tmul]

/-- `prodQuotientAlgEquiv` sends the double coset of `(g, g')` to `[H g H]` times the class of
`g'`. -/
@[simp]
theorem prodQuotientAlgEquiv_single_mk (g : (⊤ : Submonoid (G × G'))) (a : R) :
    prodQuotientAlgEquiv R (single R (HeckeCoset.mk (H.prod H') (H.prod H') g) a) =
      MonoidAlgebra.single (g.val.2 : G' ⧸ H')
        (single R (HeckeCoset.mk H H ⟨g.val.1, Submonoid.mem_top _⟩) a) := by
  have h := tensorTopAlgEquiv_single_mk_tmul_single_mk (H := H) (H' := H') R
    ⟨g.val.1, Submonoid.mem_top _⟩ ⟨g.val.2, Submonoid.mem_top _⟩ a 1
  rw [_root_.mul_one] at h
  rw [← h, prodQuotientAlgEquiv_tensorTopAlgEquiv_tmul]
  simp

/-- **The coefficients of the group algebra presentation**: the coefficient of `[H g H]` times the
class of `g'` in the image of `F` is the value of `F` at `(g, g')`. -/
@[simp]
theorem coeff_prodQuotientAlgEquiv_apply_mk (F : 𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R)
    (g : (⊤ : Submonoid G)) (g' : G') :
    (prodQuotientAlgEquiv R F).coeff (g' : G' ⧸ H') (HeckeCoset.mk H H g) =
      F (HeckeCoset.mk (H.prod H') (H.prod H') ⟨(g, g'), Submonoid.mem_top _⟩) := by
  obtain ⟨t, rfl⟩ := (tensorTopAlgEquiv (H := H) (H' := H') R).surjective F
  induction t using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ =>
    simp [add_apply, ih₁, ih₂]
  | tmul f f' =>
    simp [prodQuotientAlgEquiv_tensorTopAlgEquiv_tmul, tensorTopAlgEquiv_tmul_apply_mk,
      MonoidAlgebra.coeff_mapAlgHom, Algebra.ofId_apply, ← Algebra.commutes, ← Algebra.smul_def,
      _root_.mul_comm]

/-- `prodQuotientAlgEquiv` sends the Hecke ring of the first factor to the constants. -/
@[simp]
theorem prodQuotientAlgEquiv_inlAlgHom (f : 𝕋 (⊤ : Submonoid G) H R) :
    prodQuotientAlgEquiv R (inlAlgHom H' R f) = MonoidAlgebra.single 1 f := by
  simp [inlAlgHom_eq_tensorTopAlgEquiv, prodQuotientAlgEquiv_tensorTopAlgEquiv_tmul,
    MonoidAlgebra.one_def]

end Quotient

section Laurent

variable {v : G' →* Multiplicative ℤ}

/-- **The Laurent presentation of the Hecke ring of a product.** If `H'` is the kernel of a
surjection `v : G' → ℤ`, then the Hecke ring of `H × H'` in `G × G'` is the Laurent polynomial
algebra over the Hecke ring of `H` in `G`, the double coset of `(g, g')` corresponding to
`[H g H] T ^ v(g')`. This is `prodQuotientAlgEquiv`, with `G' ⧸ H'` identified with `ℤ` by `v`. -/
noncomputable def prodLaurentAlgEquiv (hv : Function.Surjective v) (hH' : v.ker = H') :
    𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R ≃ₐ[R] (𝕋 (⊤ : Submonoid G) H R)[T;T⁻¹] :=
  have : H'.Normal := hH' ▸ inferInstance
  (prodQuotientAlgEquiv R).trans
    (TauCeti.monoidAlgebraAlgEquivLaurentPolynomial R _ (QuotientGroup.liftEquiv H' hv hH'.symm))

/-- `prodLaurentAlgEquiv` sends the double coset of `(g, g')` to `[H g H] T ^ v(g')`. -/
@[simp]
theorem prodLaurentAlgEquiv_single_mk (hv : Function.Surjective v) (hH' : v.ker = H')
    (g : (⊤ : Submonoid (G × G'))) (a : R) :
    prodLaurentAlgEquiv R hv hH' (single R (HeckeCoset.mk (H.prod H') (H.prod H') g) a) =
      LaurentPolynomial.C (single R (HeckeCoset.mk H H ⟨g.val.1, Submonoid.mem_top _⟩) a) *
        LaurentPolynomial.T (v g.val.2).toAdd := by
  have : H'.Normal := hH' ▸ inferInstance
  rw [prodLaurentAlgEquiv, AlgEquiv.trans_apply, prodQuotientAlgEquiv_single_mk,
    TauCeti.monoidAlgebraAlgEquivLaurentPolynomial_single, QuotientGroup.liftEquiv_coe]

/-- **The coefficients of the Laurent presentation**: the coefficient of `[H g H] T ^ v(g')` in the
image of `F` is the value of `F` at `(g, g')`. -/
@[simp]
theorem coeff_prodLaurentAlgEquiv_apply_mk (hv : Function.Surjective v) (hH' : v.ker = H')
    (F : 𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R) (g : (⊤ : Submonoid G)) (g' : G') :
    (prodLaurentAlgEquiv R hv hH' F).coeff (v g').toAdd (HeckeCoset.mk H H g) =
      F (HeckeCoset.mk (H.prod H') (H.prod H') ⟨(g, g'), Submonoid.mem_top _⟩) := by
  have : H'.Normal := hH' ▸ inferInstance
  have h : (QuotientGroup.liftEquiv H' hv hH'.symm).symm (v g') = (g' : G' ⧸ H') := by
    simp [MulEquiv.symm_apply_eq]
  simp [prodLaurentAlgEquiv, h]

/-- `prodLaurentAlgEquiv` sends the Hecke ring of the first factor to the constants. -/
@[simp]
theorem prodLaurentAlgEquiv_inlAlgHom (hv : Function.Surjective v) (hH' : v.ker = H')
    (f : 𝕋 (⊤ : Submonoid G) H R) :
    prodLaurentAlgEquiv R hv hH' (inlAlgHom H' R f) = LaurentPolynomial.C f := by
  have : H'.Normal := hH' ▸ inferInstance
  simp [prodLaurentAlgEquiv]

end Laurent

end HeckeCosetModule
