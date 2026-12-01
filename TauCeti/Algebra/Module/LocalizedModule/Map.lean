/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Localizing a localization map

Let `f : M → M'` and `f₂ : N → N'` be localizations at a submonoid `S`. If a scalar `r` acts
invertibly on `M`, it acts invertibly on `M'`, because the action of `r` on `M'` is the map
induced by the action of `r` on `M`. Consequently, if `g : M → N` is a localization at a second
submonoid `T`, then so is the induced map `M' → N'`: localizations at `S` and at `T` commute. For
the module of sections of a quasi-coherent sheaf this says that restricting from `D(s)` to
`D(s t)` is a localization away from `t`.

Injectivity and surjectivity of a map `g : M → N` can partly be read off from its localization
`M' → N'`: when `S` acts regularly on `M`, `g` is injective if its localization is, and the
cokernel of `g` is `S`-torsion when the localization is surjective.

Similarly, a semilinear map `e : M →ₛₗ[res] N` along a ring isomorphism `res : A ≃+* A₀` induces
a canonical `res`-semilinear map `M_{I₀.comap res} →ₛₗ[res] N_{I₀}`
(`RingEquiv.localizedMapOfRingEquiv`), which is bijective whenever `e` is
(`RingEquiv.localizedMapOfRingEquiv_bijective`).

## Main statements

* `IsLocalizedModule.isUnit_algebraMap_of_isUnit`: invertible scalars stay invertible on a
  localization.
* `IsLocalizedModule.isLocalizedModule_map`: the map induced on localizations at `S` by a
  localization at `T` is a localization at `T`.
* `IsLocalizedModule.injective_of_map_injective`: a map out of a module on which `S` acts
  regularly is injective if its localization is.
* `IsLocalizedModule.exists_smul_mem_range_of_map_surjective`: a map whose localization is
  surjective has `S`-torsion cokernel.
* `IsLocalizedModule.iff_of_bijective_semilinearMap`: a linear map identified, along a ring
  homomorphism `σ : R →+* A`, with an `A`-linear map is a localization at `S` exactly when the
  `A`-linear map is a localization at the image of `S`.
* `IsLocalizedModule.liftOfLE_comp_map`, `IsLocalizedModule.liftOfLE_map_apply`: naturality of
  `IsLocalizedModule.liftOfLE` with respect to `IsLocalizedModule.map`.
* `RingEquiv.localizedMapOfRingEquiv`, `RingEquiv.localizedMapOfRingEquiv_bijective`:
  localization transport along a ring isomorphism `A ≃+* A₀`.
-/

public section

namespace IsLocalizedModule

variable {R : Type*} [CommSemiring R] (S : Submonoid R)

section Map

variable {T : Submonoid R}
  {M M' N N' : Type*} [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid N] [AddCommMonoid N']
  [Module R M] [Module R M'] [Module R N] [Module R N']
  (f : M →ₗ[R] M') [IsLocalizedModule S f]

include S f in
/-- A scalar acting invertibly on a module acts invertibly on each of its localizations. -/
theorem isUnit_algebraMap_of_isUnit {r : R} (h : IsUnit (algebraMap R (Module.End R M) r)) :
    IsUnit (algebraMap R (Module.End R M') r) := by
  have e : algebraMap R (Module.End R M') r = map S f f (algebraMap R (Module.End R M) r) := by
    simp [Module.algebraMap_end_eq_smul_id]
  rw [Module.End.isUnit_iff] at h ⊢
  rw [e]
  exact ⟨map_injective S f f _ h.1, map_surjective S f f _ h.2⟩

/-- Localizations at two submonoids commute: if `g : M → N` is a localization at `T`, then the
map induced by `g` between localizations at `S` is again a localization at `T`. -/
theorem isLocalizedModule_map (f₂ : N →ₗ[R] N') [IsLocalizedModule S f₂] (g : M →ₗ[R] N)
    [IsLocalizedModule T g] : IsLocalizedModule T (map S f f₂ g) where
  map_units t := isUnit_algebraMap_of_isUnit S f₂ (IsLocalizedModule.map_units g t)
  surj y := by
    obtain ⟨⟨n, s⟩, rfl⟩ := mk'_surjective S f₂ y
    obtain ⟨⟨m, t⟩, ht⟩ := IsLocalizedModule.surj T g n
    refine ⟨⟨mk' f m s, t⟩, ?_⟩
    simp only [Function.uncurry_apply_pair, map_mk', ← ht, Submonoid.smul_def, mk'_smul]
  exists_of_eq {x₁ x₂} e := by
    obtain ⟨⟨m₁, s₁⟩, rfl⟩ := mk'_surjective S f x₁
    obtain ⟨⟨m₂, s₂⟩, rfl⟩ := mk'_surjective S f x₂
    simp only [Function.uncurry_apply_pair, map_mk', mk'_eq_mk'_iff, Submonoid.smul_def,
      ← map_smul] at e
    obtain ⟨c, hc⟩ := e
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := T) (f := g) hc
    simp only [Function.uncurry_apply_pair, Submonoid.smul_def, ← mk'_smul, mk'_eq_mk'_iff]
    exact ⟨t, c, by simpa only [Submonoid.smul_def, smul_comm (t : R)] using ht⟩

variable (f₂ : N →ₗ[R] N') [IsLocalizedModule S f₂] {g : M →ₗ[R] N}

/-- If every element of `S` is regular on `M` and the localization of `g : M → N` at `S` is
injective, then `g` is injective. -/
theorem injective_of_map_injective (hS : ∀ s : S, IsSMulRegular M (s : R))
    (h : Function.Injective (map S f f₂ g)) : Function.Injective g := by
  refine Function.Injective.of_comp (f := f₂) ?_
  rw [← LinearMap.coe_comp, ← map_comp S f f₂ g, LinearMap.coe_comp]
  exact h.comp ((injective_iff_isRegular S f).mpr hS)

/-- If the localization of `g : M → N` at `S` is surjective, then the cokernel of `g` is
`S`-torsion: some element of `S` carries each `y : N` into the range of `g`. -/
theorem exists_smul_mem_range_of_map_surjective (h : Function.Surjective (map S f f₂ g))
    (y : N) : ∃ s : S, s • y ∈ LinearMap.range g := by
  obtain ⟨p, hp⟩ := h (f₂ y)
  obtain ⟨⟨x, s⟩, rfl⟩ := mk'_surjective S f p
  rw [Function.uncurry_apply_pair, map_mk', mk'_eq_iff, ← LinearMap.map_smul_of_tower] at hp
  obtain ⟨c, hc⟩ := exists_of_eq (S := S) hp
  exact ⟨c * s, c • x, by rw [LinearMap.map_smul_of_tower, hc, mul_smul]⟩

end Map

/-- **Localizations transported along semilinear bijections.** Let `σ : R →+* A` be a ring
homomorphism, `f : M →ₗ[R] N` an `R`-linear map and `f' : M' →ₗ[A] N'` an `A`-linear map. If `f`
corresponds to `f'` under `σ`-semilinear bijections `M → M'` and `N → N'`, then `f` is a
localization at `S` if and only if `f'` is a localization at the image `S.map σ`. -/
theorem iff_of_bijective_semilinearMap {A : Type*} [CommSemiring A] {σ : R →+* A}
    {M N M' N' : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid M'] [AddCommMonoid N']
    [Module R M] [Module R N] [Module A M'] [Module A N'] (f : M →ₗ[R] N) (f' : M' →ₗ[A] N')
    (eM : M →ₛₗ[σ] M') (eN : N →ₛₗ[σ] N') (heM : Function.Bijective eM)
    (heN : Function.Bijective eN) (h : ∀ x, eN (f x) = f' (eM x)) :
    IsLocalizedModule S f ↔ IsLocalizedModule (S.map σ) f' := by
  -- View `M'` and `N'` as `R`-modules through `σ`; then `eM`, `eN` are `R`-linear bijections.
  let := σ.toAlgebra
  let := Module.compHom M' σ
  let := Module.compHom N' σ
  have : IsScalarTower R A M' := SMul.comp.isScalarTower σ
  have : IsScalarTower R A N' := SMul.comp.isScalarTower σ
  let eM' : M →ₗ[R] M' := ⟨eM.toAddHom, eM.map_smulₛₗ⟩
  let eN' : N →ₗ[R] N' := ⟨eN.toAddHom, eN.map_smulₛₗ⟩
  rw [← comp_iff_of_bijective_left S eN' heN,
    show eN' ∘ₗ f = f'.restrictScalars R ∘ₗ eM' from LinearMap.ext h,
    comp_iff_of_bijective_right S eM' heM, ← restrictScalars_iff]
  -- For the algebra structure `σ.toAlgebra`, the image `algebraMapSubmonoid A S` is `S.map σ`.
  rw [Algebra.algebraMapSubmonoid, RingHom.algebraMap_toAlgebra]

end IsLocalizedModule

namespace IsLocalizedModule

variable {R : Type*} [CommSemiring R] (S₁ S₂ : Submonoid R) (h : S₁ ≤ S₂)
  {M M₁ M₂ N N₁ N₂ : Type*}
  [AddCommMonoid M] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid N] [AddCommMonoid N₁] [AddCommMonoid N₂]
  [Module R M] [Module R M₁] [Module R M₂]
  [Module R N] [Module R N₁] [Module R N₂]
  (f₁ : M →ₗ[R] M₁) (f₂ : M →ₗ[R] M₂) (g₁ : N →ₗ[R] N₁) (g₂ : N →ₗ[R] N₂)
  [IsLocalizedModule S₁ f₁] [IsLocalizedModule S₂ f₂]
  [IsLocalizedModule S₁ g₁] [IsLocalizedModule S₂ g₂]

/-- `IsLocalizedModule.liftOfLE` is natural with respect to `IsLocalizedModule.map`:
passing along an inclusion of submonoids `S₁ ≤ S₂` commutes with the localized map of `u`. -/
theorem liftOfLE_comp_map (u : M →ₗ[R] N) :
    liftOfLE S₁ S₂ h g₁ g₂ ∘ₗ map S₁ f₁ g₁ u =
      map S₂ f₂ g₂ u ∘ₗ liftOfLE S₁ S₂ h f₁ f₂ := by
  refine IsLocalizedModule.ext S₁ f₁ (fun s ↦ map_units g₂ ⟨s.val, h s.property⟩) ?_
  ext m
  simp

/-- Pointwise naturality of `IsLocalizedModule.liftOfLE` with respect to
`IsLocalizedModule.map`. -/
theorem liftOfLE_map_apply (u : M →ₗ[R] N) (x : M₁) :
    liftOfLE S₁ S₂ h g₁ g₂ (map S₁ f₁ g₁ u x) =
      map S₂ f₂ g₂ u (liftOfLE S₁ S₂ h f₁ f₂ x) :=
  LinearMap.congr_fun (liftOfLE_comp_map S₁ S₂ h f₁ f₂ g₁ g₂ u) x

end IsLocalizedModule

namespace RingEquiv

section RingEquivTransfer

variable {A A₀ M N : Type*} [CommSemiring A] [CommSemiring A₀]
  [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A₀ N]
  (res : A ≃+* A₀) (e : M →ₛₗ[(res : A →+* A₀)] N)

private noncomputable def localizedMapOfRingEquivBase (I₀ : Ideal A₀) [I₀.IsPrime] :
    letI := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
    M →ₗ[A] LocalizedModule I₀.primeCompl N :=
  letI := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
  have hsmul (a : A) (y : LocalizedModule I₀.primeCompl N) :
      a • y = res a • y := rfl
  { toFun x := LocalizedModule.mk (e x) 1
    map_add' x y := by
      rw [e.map_add, ← LocalizedModule.mkLinearMap_apply I₀.primeCompl N,
        ← LocalizedModule.mkLinearMap_apply I₀.primeCompl N (e x),
        ← LocalizedModule.mkLinearMap_apply I₀.primeCompl N (e y), map_add]
    map_smul' a x := by
      rw [RingHom.id_apply, e.map_smulₛₗ, RingEquiv.coe_toRingHom, hsmul,
        LocalizedModule.smul'_mk] }

private lemma localizedMapOfRingEquiv_isUnit (I₀ : Ideal A₀) [I₀.IsPrime]
    (s : (I₀.comap (res : A →+* A₀)).primeCompl) :
    letI := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
    IsUnit (algebraMap A (Module.End A (LocalizedModule I₀.primeCompl N)) s) := by
  let := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
  have hsmul (a : A) (y : LocalizedModule I₀.primeCompl N) :
      a • y = res a • y := rfl
  rw [Module.End.isUnit_iff]
  let t : I₀.primeCompl := ⟨res s, s.property⟩
  refine ⟨fun y₁ y₂ heq ↦ ?_, fun y ↦ ⟨LocalizedModule.divBy t y, ?_⟩⟩
  · dsimp only [Module.algebraMap_end_apply] at heq
    rw [hsmul, hsmul, ← Submonoid.smul_def t, ← Submonoid.smul_def t] at heq
    exact IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap I₀.primeCompl N) t heq
  · induction y using LocalizedModule.induction_on with | h n r =>
    dsimp only [Module.algebraMap_end_apply]
    rw [hsmul, LocalizedModule.divBy_apply, LocalizedModule.liftOn_mk]
    dsimp only
    rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def t n,
      LocalizedModule.mk_cancel_common_right]

/-- Canonical `res`-semilinear map between localizations at `I₀.comap res` and `I₀` induced by
a `res`-semilinear map `e : M →ₛₗ[res] N`. -/
noncomputable def localizedMapOfRingEquiv (I₀ : Ideal A₀) [I₀.IsPrime] :
    LocalizedModule (I₀.comap (res : A →+* A₀)).primeCompl M →ₛₗ[(res : A →+* A₀)]
      LocalizedModule I₀.primeCompl N :=
  letI := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
  { toFun := LocalizedModule.lift (I₀.comap (res : A →+* A₀)).primeCompl
      (localizedMapOfRingEquivBase res e I₀) (localizedMapOfRingEquiv_isUnit (N := N) res I₀)
    map_add' := (LocalizedModule.lift (I₀.comap (res : A →+* A₀)).primeCompl
      (localizedMapOfRingEquivBase res e I₀)
      (localizedMapOfRingEquiv_isUnit (N := N) res I₀)).map_add
    map_smul' a x := (LocalizedModule.lift (I₀.comap (res : A →+* A₀)).primeCompl
      (localizedMapOfRingEquivBase res e I₀)
      (localizedMapOfRingEquiv_isUnit (N := N) res I₀)).map_smul a x }

@[simp]
theorem localizedMapOfRingEquiv_mk (I₀ : Ideal A₀) [I₀.IsPrime] (x : M)
    (s : (I₀.comap (res : A →+* A₀)).primeCompl) :
    res.localizedMapOfRingEquiv e I₀ (LocalizedModule.mk x s) =
      LocalizedModule.mk (e x) ⟨res s, s.property⟩ := by
  let t : I₀.primeCompl := ⟨res s, s.property⟩
  have hmul : t • res.localizedMapOfRingEquiv e I₀ (LocalizedModule.mk x s) =
      LocalizedModule.mk (e x) 1 := by
    let := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
    have hs : res.localizedMapOfRingEquiv e I₀ (s.val • LocalizedModule.mk x s) =
        res s • res.localizedMapOfRingEquiv e I₀ (LocalizedModule.mk x s) :=
      (res.localizedMapOfRingEquiv e I₀).map_smulₛₗ s.val _
    rw [Submonoid.smul_def, ← hs, LocalizedModule.smul'_mk, ← Submonoid.smul_def,
      LocalizedModule.mk_cancel]
    exact LocalizedModule.lift_mk_one (S := (I₀.comap (res : A →+* A₀)).primeCompl)
      (g := localizedMapOfRingEquivBase res e I₀)
      (localizedMapOfRingEquiv_isUnit (N := N) res I₀) x
  have hmk : LocalizedModule.mk (e x) (1 : I₀.primeCompl) = t • LocalizedModule.mk (e x) t := by
    rw [Submonoid.smul_def, LocalizedModule.smul'_mk, ← Submonoid.smul_def t,
      LocalizedModule.mk_cancel]
  rw [hmk] at hmul
  exact IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap I₀.primeCompl N) t hmul

/-- When `e : M →ₛₗ[res] N` is bijective, `RingEquiv.localizedMapOfRingEquiv res e I₀` is a
bijective `res`-semilinear map. -/
theorem localizedMapOfRingEquiv_bijective (I₀ : Ideal A₀) [I₀.IsPrime]
    (he : Function.Bijective e) :
    Function.Bijective (res.localizedMapOfRingEquiv e I₀) := by
  constructor
  · intro z₁ z₂ h
    induction z₁ using LocalizedModule.induction_on with | h m₁ s₁ =>
    induction z₂ using LocalizedModule.induction_on with | h m₂ s₂ =>
    rw [localizedMapOfRingEquiv_mk, localizedMapOfRingEquiv_mk, LocalizedModule.mk_eq] at h
    obtain ⟨⟨c₀, hc₀⟩, hc⟩ := h
    have hcmem : res.symm c₀ ∈ (I₀.comap (res : A →+* A₀)).primeCompl := fun hmem ↦
      hc₀ (by simpa [Ideal.mem_comap] using hmem)
    rw [LocalizedModule.mk_eq]
    refine ⟨⟨res.symm c₀, hcmem⟩, he.1 ?_⟩
    simp only [Submonoid.smul_def] at hc ⊢
    rw [e.map_smulₛₗ, e.map_smulₛₗ, e.map_smulₛₗ, e.map_smulₛₗ]
    simp only [RingEquiv.coe_toRingHom, res.apply_symm_apply]
    exact hc
  · intro w
    induction w using LocalizedModule.induction_on with | h n r =>
    obtain ⟨m, rfl⟩ := he.2 n
    have hsmem : res.symm r ∈ (I₀.comap (res : A →+* A₀)).primeCompl := fun hmem ↦
      r.property (by simpa [Ideal.mem_comap] using hmem)
    refine ⟨LocalizedModule.mk m ⟨res.symm r, hsmem⟩, ?_⟩
    rw [localizedMapOfRingEquiv_mk]
    congr 1
    exact Subtype.ext (res.apply_symm_apply r)

/-- Transfer of subsingleton localization along a bijective `res`-semilinear map. -/
theorem subsingleton_localizedModule_iff (I₀ : Ideal A₀) [I₀.IsPrime]
    (he : Function.Bijective e) :
    Subsingleton (LocalizedModule (I₀.comap (res : A →+* A₀)).primeCompl M) ↔
      Subsingleton (LocalizedModule I₀.primeCompl N) :=
  (Equiv.ofBijective _ (res.localizedMapOfRingEquiv_bijective e I₀ he)).subsingleton_congr

/-- Transfer of nontrivial localization along a bijective `res`-semilinear map. -/
theorem nontrivial_localizedModule_iff (I₀ : Ideal A₀) [I₀.IsPrime]
    (he : Function.Bijective e) :
    Nontrivial (LocalizedModule (I₀.comap (res : A →+* A₀)).primeCompl M) ↔
      Nontrivial (LocalizedModule I₀.primeCompl N) :=
  (Equiv.ofBijective _ (res.localizedMapOfRingEquiv_bijective e I₀ he)).nontrivial_congr

end RingEquivTransfer

end RingEquiv
