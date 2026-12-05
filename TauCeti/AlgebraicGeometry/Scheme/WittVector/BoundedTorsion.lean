/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Power
public import TauCeti.AlgebraicGeometry.Scheme.WittVector.Ideal
public import TauCeti.RingTheory.WittVector.BoundedTorsion

/-!
# Witt ideal sheaves up to bounded torsion

Let `X` be a scheme on which a prime `p` vanishes. This file decides when Witt ideal sheaves agree
in the *isogeny category*, the Serre quotient of sheaves of abelian groups on `X` by the sheaves of
bounded torsion (`CategoryTheory.ObjectProperty.isBoundedTorsion`). For ideal sheaves `I ≤ J`,
the inclusion `WI ⟶ WJ` of Witt ideal sheaves is an isomorphism up to bounded torsion exactly when
a uniform `p`-power of every section of `J` is a section of `I`: some `c` has `a ^ p ^ c ∈ I(U)`
for every affine open `U` and every `a ∈ J(U)`. More precisely, a nonzero natural number `e`
kills the cokernel of `WI ⟶ WJ` exactly when `a ^ p ^ k ∈ I(U)` for all such `a`, where `p ^ k`
is the `p`-part of `e`. Taking `I = 0`, the Witt ideal sheaf `WJ` has bounded torsion exactly
when `J` is nil of bounded exponent, and then restricting Witt vectors to the closed subscheme
`V(J)` is an isomorphism `WO_X ≅ ι_* WO_{V(J)}` up to bounded torsion.

Two consequences. Rational Witt vector sheaves do not see a nilpotent ideal sheaf: when the
nilradical of `X` is nilpotent, as on a noetherian scheme, `WO_X` and `ι_* WO_{X_red}` agree in the
isogeny category. And for `I ≤ J`, the Witt ideal sheaves `WI` and `WJ` agree up to bounded torsion
as soon as `J` has a uniform `p`-power inside `I`, as for two ideal sheaves with the same radical
one of which contains a power of the other. In particular `W(Iⁿ) ⟶ WI` is an isomorphism up to
bounded torsion for every `n ≥ 1`.

The proofs are sectionwise. The ring-level input is `WittVector.forall_nsmul_mem_ideal_iff`: in
characteristic `p`, `e` carries `W(J)` into `W(I)` exactly when `a ^ p ^ k ∈ I` for `a ∈ J`, read
off the Teichmüller representatives, whose `k`-th Witt coordinate after multiplying by `p ^ k` is
`a ^ p ^ k`. Over an arbitrary open `U`, the sections of `WI` are the Witt vectors with coordinates
in the kernel of `Γ(X, U) → Γ(V(I), ι⁻¹ U)`, that is, in the sections
`AlgebraicGeometry.Scheme.IdealSheafData.sections` of `I` over `U`, which are described through
affine opens by
`AlgebraicGeometry.Scheme.IdealSheafData.mem_sections_of_forall_affineOpens` and
`AlgebraicGeometry.Scheme.IdealSheafData.map_mem_ideal`.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.wittIdealSheafInclusion`: for `I ≤ J`, the
  monomorphism `WI ⟶ WJ` of Witt ideal sheaves over `WO_X`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isKilledBy_cokernel_wittIdealSheafInclusion_iff`: a
  nonzero `e` kills `WJ / WI` iff `a ^ p ^ k ∈ I(U)` for all affine `U` and `a ∈ J(U)`, with `p ^ k`
  the `p`-part of `e`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittIdealSheafInclusion_iff`: `WI ⟶ WJ`
  is an isomorphism up to bounded torsion iff a uniform `p`-power of every section of `J` lies
  in `I`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittIdealSheafInclusion_pow`: for `n ≠ 0`,
  `W(Iⁿ) ⟶ WI` is an isomorphism up to bounded torsion.
* `AlgebraicGeometry.Scheme.IdealSheafData.isKilledBy_wittIdealSheaf_iff`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isBoundedTorsion_wittIdealSheaf_iff`: `e` kills `WJ`
  iff `a ^ p ^ k = 0` for all affine `U` and `a ∈ J(U)`; `WJ` has bounded torsion iff `J` is nil
  of bounded exponent.
* `AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittVectorSheafRestrict_iff`:
  `WO_X ⟶ ι_* WO_{V(J)}` is an isomorphism up to bounded torsion iff `J` is nil of bounded
  exponent; in particular when `J` is nilpotent
  (`AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittVectorSheafRestrict_of_isNilpotent`).

## References

* P. Berthelot, S. Bloch and H. Esnault, *On Witt vector cohomology for singular varieties*,
  Compos. Math. 143 (2007), Proposition 2.1 and its proof.
* A. Chatzistamatiou and K. Rülling, *Hodge–Witt cohomology and Witt-rational singularities*,
  Doc. Math. 17 (2012), §3.7 and Lemma 4.6.2.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable (p : ℕ) [hp : Fact p.Prime] {X : Scheme.{u}}

/-- A map into `WO_X` vanishes after restriction to `V(I)` exactly when, over every open, its
sections are sections of the Witt ideal sheaf `WI`. -/
private theorem comp_wittVectorSheafRestrict_eq_zero_iff (I : X.IdealSheafData)
    {F : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ X.wittVectorAddCommGrpSheaf p) :
    f ≫ I.wittVectorSheafRestrict p = 0 ↔
      ∀ U : X.Opens, (f.hom.app (op U)).hom.range ≤ ((I.wittIdealSheafι p).hom.app (op U)).hom.range
    := by
  simp_rw [TopCat.Sheaf.range_app_eq_ker_app (I.shortExact_wittIdealSheaf p).exact]
  refine ⟨fun h U _ ⟨x, hx⟩ ↦ hx ▸ congr(($h).hom.app (op U) x), fun h ↦ ?_⟩
  ext ⟨U⟩ x
  exact h U ⟨x, rfl⟩

/-- The inclusion `WI ⟶ WJ` of Witt ideal sheaves for ideal sheaves `I ≤ J`: both are subsheaves
of `WO_X`, and a Witt vector with coordinates vanishing on `V(I)` vanishes on `V(J) ⊆ V(I)`. -/
def wittIdealSheafInclusion {I J : X.IdealSheafData} (h : I ≤ J) :
    I.wittIdealSheaf p ⟶ J.wittIdealSheaf p :=
  (KernelFork.IsLimit.lift' (J.isLimitWittIdealSheafKernelFork p) (I.wittIdealSheafι p) <|
    (J.comp_wittVectorSheafRestrict_eq_zero_iff p _).2 fun U y hy ↦
      (J.mem_range_wittIdealSheafι_app_iff p U y).2 <| WittVector.ideal_mono
        (fun _ ha ↦ RingHom.mem_ker.2 <| (J.mem_sections_iff).1 <|
          sections_mono h U <| (I.mem_sections_iff).2 <| RingHom.mem_ker.1 ha)
        ((I.mem_range_wittIdealSheafι_app_iff p U y).1 hy)).val

@[reassoc (attr := simp)]
theorem wittIdealSheafInclusion_wittIdealSheafι {I J : X.IdealSheafData} (h : I ≤ J) :
    wittIdealSheafInclusion p h ≫ J.wittIdealSheafι p = I.wittIdealSheafι p :=
  (KernelFork.IsLimit.lift' _ _ _).property

instance {I J : X.IdealSheafData} (h : I ≤ J) : Mono (wittIdealSheafInclusion p h) :=
  mono_of_mono_fac (wittIdealSheafInclusion_wittIdealSheafι p h)

/-- The inclusion `WI ⟶ WI` is the identity. -/
@[simp]
theorem wittIdealSheafInclusion_refl (I : X.IdealSheafData) :
    wittIdealSheafInclusion p (le_refl I) = 𝟙 _ := by
  rw [← cancel_mono (I.wittIdealSheafι p), wittIdealSheafInclusion_wittIdealSheafι,
    Category.id_comp]

/-- The inclusions `WI ⟶ WJ ⟶ WK` compose to the inclusion `WI ⟶ WK`. -/
@[reassoc (attr := simp)]
theorem wittIdealSheafInclusion_comp {I J K : X.IdealSheafData} (h₁ : I ≤ J) (h₂ : J ≤ K) :
    wittIdealSheafInclusion p h₁ ≫ wittIdealSheafInclusion p h₂ =
      wittIdealSheafInclusion p (h₁.trans h₂) := by
  rw [← cancel_mono (K.wittIdealSheafι p), Category.assoc]
  simp only [wittIdealSheafInclusion_wittIdealSheafι]

/-- A natural number `e` kills `WJ / WI` exactly when `e • (WJ ⟶ WO_X)` factors through `WI`,
that is, when it vanishes after restriction to `V(I)`. -/
private theorem isKilledBy_cokernel_wittIdealSheafInclusion_iff_comp_eq_zero
    {I J : X.IdealSheafData} (h : I ≤ J) (e : ℕ) :
    isKilledBy _ e (cokernel (wittIdealSheafInclusion p h)) ↔
      (e • J.wittIdealSheafι p) ≫ I.wittVectorSheafRestrict p = 0 := by
  rw [prop_isKilledBy_iff, ← cancel_epi (cokernel.π (wittIdealSheafInclusion p h)),
    Preadditive.comp_nsmul, Category.comp_id, comp_zero]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · -- `e • 𝟙` dies in the cokernel, so it factors through the monomorphism `WI ⟶ WJ`
    have hπ : (e • 𝟙 _) ≫ cokernel.π (wittIdealSheafInclusion p h) = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, h0]
    rw [← Category.id_comp (J.wittIdealSheafι p), ← Preadditive.nsmul_comp,
      ← Abelian.monoLift_comp _ _ hπ]
    simp only [Category.assoc, wittIdealSheafInclusion_wittIdealSheafι_assoc,
      wittIdealSheafι_wittVectorSheafRestrict, comp_zero]
  · -- conversely, lift `e • (WJ ⟶ WO_X)` to `m : WJ ⟶ WI`, so that `m ≫ (WI ⟶ WJ) = e • 𝟙`
    obtain ⟨m, hm⟩ := KernelFork.IsLimit.lift' (I.isLimitWittIdealSheafKernelFork p) _ h0
    have hmf : m ≫ wittIdealSheafInclusion p h = e • 𝟙 _ := by
      rw [← cancel_mono (J.wittIdealSheafι p), Category.assoc,
        wittIdealSheafInclusion_wittIdealSheafι, Preadditive.nsmul_comp, Category.id_comp]
      exact hm
    rw [← Category.id_comp (cokernel.π _), ← Preadditive.nsmul_comp, ← hmf, Category.assoc,
      cokernel.condition, comp_zero]

/-- A natural number `e` kills `WJ / WI` exactly when, over every open `U`, it carries the
sections of `WJ` into those of `WI`. -/
private theorem isKilledBy_cokernel_wittIdealSheafInclusion_iff_forall {I J : X.IdealSheafData}
    (h : I ≤ J) (e : ℕ) :
    isKilledBy _ e (cokernel (wittIdealSheafInclusion p h)) ↔
      ∀ (U : X.Opens), ∀ y ∈ WittVector.ideal p (RingHom.ker (J.subschemeι.app U).hom),
        e • y ∈ WittVector.ideal p (RingHom.ker (I.subschemeι.app U).hom) := by
  rw [isKilledBy_cokernel_wittIdealSheafInclusion_iff_comp_eq_zero p h,
    I.comp_wittVectorSheafRestrict_eq_zero_iff p]
  -- on sections, `e • (WJ ⟶ WO_X)` is `x ↦ e • x` by definition of the additive structure
  refine forall_congr' fun U ↦ ⟨fun H y hy ↦ ?_, fun H _ ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (J.mem_range_wittIdealSheafι_app_iff p U y).2 hy
    exact (I.mem_range_wittIdealSheafι_app_iff p U _).1 (H ⟨x, rfl⟩)
  · subst hx
    exact (I.mem_range_wittIdealSheafι_app_iff p U _).2
      (H _ ((J.mem_range_wittIdealSheafι_app_iff p U _).1 ⟨x, rfl⟩))

/-- **Witt ideal sheaves up to bounded torsion.** Let `p` vanish on `X` and `I ≤ J` be ideal
sheaves. A nonzero natural number `e` kills the cokernel of `WI ⟶ WJ` exactly when
`a ^ p ^ k ∈ I(U)` for every affine open `U` and every `a ∈ J(U)`, where `p ^ k` is the largest
power of `p` dividing `e`. -/
theorem isKilledBy_cokernel_wittIdealSheafInclusion_iff (hX : (p : Γ(X, ⊤)) = 0)
    {I J : X.IdealSheafData} (h : I ≤ J) {e : ℕ} (he : e ≠ 0) :
    isKilledBy _ e (cokernel (wittIdealSheafInclusion p h)) ↔
      ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, a ^ p ^ e.factorization p ∈ I.ideal U := by
  rw [isKilledBy_cokernel_wittIdealSheafInclusion_iff_forall]
  refine ⟨fun H U a ha ↦ ?_, fun H U y hy ↦ ?_⟩
  · rcases subsingleton_or_charP hX U with hU | hU
    · exact Subsingleton.elim (0 : Γ(X, U)) (a ^ _) ▸ Ideal.zero_mem _
    · have := (WittVector.forall_nsmul_mem_ideal_iff he).1 (H U)
      rw [ker_subschemeι_app, ker_subschemeι_app] at this
      exact this a ha
  · rcases subsingleton_or_charP hX U with hU | hU
    · have hy0 : e • y = 0 := WittVector.ext fun _ ↦ Subsingleton.elim _ _
      exact hy0 ▸ Ideal.zero_mem _
    · refine (WittVector.forall_nsmul_mem_ideal_iff he).2 (fun a ha ↦ ?_) y hy
      -- Over a general open `U`, test membership in the kernels on affine opens `V ⊆ U`.
      have ha : a ∈ J.sections U := (J.mem_sections_iff).2 (RingHom.mem_ker.1 ha)
      refine RingHom.mem_ker.2 <| (I.mem_sections_iff).1 <| mem_sections_of_forall_affineOpens
        fun V i ↦ ?_
      exact map_pow (X.presheaf.map i.op).hom a _ ▸ H V _ (map_mem_ideal ha V i)

/-- **Witt ideal sheaves agree up to bounded torsion along uniform `p`-powers.** Let `p` vanish
on `X` and `I ≤ J` be ideal sheaves. The inclusion `WI ⟶ WJ` is an isomorphism modulo the
sheaves of bounded torsion exactly when some `c` has `a ^ p ^ c ∈ I(U)` for every affine open `U`
and every `a ∈ J(U)`. -/
theorem isoModSerre_wittIdealSheafInclusion_iff (hX : (p : Γ(X, ⊤)) = 0)
    {I J : X.IdealSheafData} (h : I ≤ J) :
    (isBoundedTorsion _).isoModSerre (wittIdealSheafInclusion p h) ↔
      ∃ c : ℕ, ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, a ^ p ^ c ∈ I.ideal U := by
  rw [isoModSerre_iff_of_mono, epiModSerre_iff, prop_isBoundedTorsion_iff_exists_isKilledBy]
  refine ⟨fun ⟨e, he, H⟩ ↦ ⟨_, (isKilledBy_cokernel_wittIdealSheafInclusion_iff p hX h he).1 H⟩,
    fun ⟨c, H⟩ ↦ ⟨p ^ c, pow_ne_zero c hp.out.ne_zero, ?_⟩⟩
  rwa [isKilledBy_cokernel_wittIdealSheafInclusion_iff p hX h (pow_ne_zero c hp.out.ne_zero),
    Nat.factorization_pow_self hp.out]

/-- **Witt ideal sheaves of powers.** If `p` vanishes on `X`, then for `n ≠ 0` the inclusion
`W(Iⁿ) ⟶ WI` is an isomorphism modulo the sheaves of bounded torsion. -/
theorem isoModSerre_wittIdealSheafInclusion_pow (hX : (p : Γ(X, ⊤)) = 0) (I : X.IdealSheafData)
    {n : ℕ} (hn : n ≠ 0) :
    (isBoundedTorsion _).isoModSerre (wittIdealSheafInclusion p (I.pow_le_self hn)) := by
  -- Every `a ∈ I(U)` has `a ^ p ^ n ∈ I(U) ^ n`, since `n ≤ p ^ n`.
  refine (isoModSerre_wittIdealSheafInclusion_iff p hX _).2 ⟨n, fun U a ha ↦ ?_⟩
  rw [ideal_pow, Pi.pow_apply]
  exact Ideal.pow_le_pow_right (Nat.lt_pow_self hp.out.one_lt).le (Ideal.pow_mem_pow ha _)

/-- **Witt ideal sheaves of nil ideal sheaves.** Let `p` vanish on `X`. A nonzero natural number
`e` kills the Witt ideal sheaf `WJ` exactly when `a ^ p ^ k = 0` for every affine open `U` and every
`a ∈ J(U)`, where `p ^ k` is the largest power of `p` dividing `e`. -/
theorem isKilledBy_wittIdealSheaf_iff (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData) {e : ℕ}
    (he : e ≠ 0) :
    isKilledBy _ e (J.wittIdealSheaf p) ↔
      ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, a ^ p ^ e.factorization p = 0 := by
  -- `W(0) = 0`, so the cokernel of `W(0) ⟶ WJ` is `WJ`.
  have hf : wittIdealSheafInclusion p (bot_le : ⊥ ≤ J) = 0 :=
    (isZero_wittIdealSheaf_bot (p := p)).eq_of_src _ _
  rw [(isKilledBy _ e).prop_iff_of_iso (cokernelIsoOfEq hf ≪≫ cokernelZeroIsoTarget).symm,
    isKilledBy_cokernel_wittIdealSheafInclusion_iff p hX bot_le he]
  simp only [ideal_bot, Pi.bot_apply, Ideal.mem_bot]

/-- **Witt ideal sheaves of bounded torsion.** If `p` vanishes on `X`, the Witt ideal sheaf `WJ`
has bounded torsion exactly when `J` is nil of bounded exponent: some `c` has `a ^ p ^ c = 0` for
every affine open `U` and every `a ∈ J(U)`. -/
theorem isBoundedTorsion_wittIdealSheaf_iff (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData) :
    isBoundedTorsion _ (J.wittIdealSheaf p) ↔
      ∃ c : ℕ, ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, a ^ p ^ c = 0 := by
  rw [prop_isBoundedTorsion_iff_exists_isKilledBy]
  refine ⟨fun ⟨e, he, H⟩ ↦ ⟨_, (isKilledBy_wittIdealSheaf_iff p hX J he).1 H⟩,
    fun ⟨c, H⟩ ↦ ⟨p ^ c, pow_ne_zero c hp.out.ne_zero, ?_⟩⟩
  rwa [isKilledBy_wittIdealSheaf_iff p hX J (pow_ne_zero c hp.out.ne_zero),
    Nat.factorization_pow_self hp.out]

/-- **Rational Witt vectors do not see nilpotents of bounded exponent.** If `p` vanishes on `X`,
restricting Witt vectors to the closed subscheme `V(J)`, `WO_X ⟶ ι_* WO_{V(J)}`, is an isomorphism
modulo the sheaves of bounded torsion exactly when `J` is nil of bounded exponent. -/
theorem isoModSerre_wittVectorSheafRestrict_iff (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData) :
    (isBoundedTorsion _).isoModSerre (J.wittVectorSheafRestrict p) ↔
      ∃ c : ℕ, ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, a ^ p ^ c = 0 := by
  rw [isoModSerre_iff_of_epi, monoModSerre_iff, ← isBoundedTorsion_wittIdealSheaf_iff p hX J]
  exact (isBoundedTorsion _).prop_iff_of_iso
    ((kernelIsKernel _).conePointUniqueUpToIso (J.isLimitWittIdealSheafKernelFork p))

/-- **Rational Witt vectors do not see a nilpotent ideal sheaf.** If `p` vanishes on `X` and the
ideal sheaf `J` is nilpotent, for instance the nilradical of a noetherian scheme, then restricting
Witt vectors to `V(J)`, `WO_X ⟶ ι_* WO_{V(J)}`, is an isomorphism modulo the sheaves of bounded
torsion. -/
theorem isoModSerre_wittVectorSheafRestrict_of_isNilpotent (hX : (p : Γ(X, ⊤)) = 0)
    {J : X.IdealSheafData} (hJ : IsNilpotent J) :
    (isBoundedTorsion _).isoModSerre (J.wittVectorSheafRestrict p) := by
  obtain ⟨n, hn⟩ := hJ
  refine (isoModSerre_wittVectorSheafRestrict_iff p hX J).2 ⟨n, fun U a ha ↦ ?_⟩
  -- `a ^ n` is a section of `J ^ n = 0`, and `n ≤ p ^ n`.
  have han : a ^ n ∈ (J ^ n).ideal U := by
    rw [ideal_pow, Pi.pow_apply]
    exact Ideal.pow_mem_pow ha n
  rw [hn, zero_eq_bot, ideal_bot, Pi.bot_apply, Ideal.mem_bot] at han
  exact pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le han

end AlgebraicGeometry.Scheme.IdealSheafData
