/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LogCanonical
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Pluriforms with poles along an effective Cartier divisor

Let `X` be a smooth scheme over `Spec R` and `E` an effective Cartier divisor on `X`, with twisted
canonical line `ω_{X/R}(E) = det Ω_{X/R} ⊗ 𝒪_X(E)` (`TauCeti.AlgebraicGeometry.logCanonical`).
The *`m`-pluriforms* of the pair `(X, E)` are the global sections of the tensor power
`ω_{X/R}(E)^{⊗m}`. Locally, where `E` is cut out by a nonzerodivisor `t`, their local sections
correspond to `m`-fold tensors of top-degree forms that become regular after multiplication by
`tᵐ`; for a reduced strict normal-crossing divisor these are classically the logarithmic
`m`-pluriforms (Esnault–Viehweg, Definition 2.1 and Properties 2.2). Neither identification is
made in this file.

These modules carry the operations needed to compare the plurigenera of different pairs:

* in degree zero they are the regular functions on `X` (`pluriformSectionsZeroEquiv`), and in
  degree one the global sections of `ω_{X/R}(E)` (`pluriformSectionsOneEquiv`);
* pluriforms of degrees `m` and `n` multiply to a pluriform of degree `n + m`
  (`pluriformMul`), the product vanishes nowhere exactly where both factors vanish nowhere
  (`nonvanishingLocus_pluriformMul`), and on a reduced irreducible scheme a product of nonzero
  pluriforms is nonzero (`pluriformMul_ne_zero`);
* pluriforms pull back along every morphism `f : X ⟶ Y` over `Spec R` whose cotangent map is an
  isomorphism, such as an open immersion or an isomorphism, once `f⁻¹ E` is effective Cartier
  (`pluriformPullback`), an instance of the pullback of sections of tensor powers along an
  identification `f^* L ≅ M` of line bundles (`pullbackTensorPowSectionsOfIso`). The
  nonvanishing locus of a pulled-back pluriform is the preimage
  (`nonvanishingLocus_pluriformPullback`), so pullback is injective when `f` is dominant and `Y`
  is reduced (`injective_pluriformPullback`), and bijective when `f` is an isomorphism
  (`pluriformPullbackEquivOfIsIso`).

The pair `(X, E)` satisfies `NegLogKodaira` when it has no nonzero `m`-pluriform for any `m > 0`.
For a reduced strict normal-crossing divisor on a smooth proper variety this is classically the
condition that the logarithmic Kodaira dimension of `X ∖ E` is `-∞`; for an arbitrary effective
Cartier divisor it is just this vanishing condition on the twisted plurigenera. Degree zero is
excluded: the constant function `1` is a nonzero `0`-pluriform on every nonempty scheme
(`nontrivial_pluriformSections_zero`). The condition is invariant under isomorphisms of pairs
(`negLogKodaira_iff_of_isIso`), passes from a dense open to the whole of a reduced scheme
(`NegLogKodaira.of_isDominant`), and fails on a nonempty scheme whose twisted canonical line is
trivial (`not_negLogKodaira_of_mk_logCanonical_eq_one`); classically this is the case for an
elliptic curve with empty boundary and for the projective line with boundary `{0, ∞}`.

## Main declarations

* `TauCeti.AlgebraicGeometry.pluriformSections R X hE m`: the global sections of
  `ω_{X/R}(E)^{⊗m}`.
* `TauCeti.AlgebraicGeometry.pluriformMul`: multiplication of pluriforms.
* `TauCeti.AlgebraicGeometry.pullbackTensorPowSectionsOfIso`: pullback of sections of tensor
  powers along an identification `f^* L ≅ M` of line bundles.
* `TauCeti.AlgebraicGeometry.pluriformPullback`: pullback of pluriforms along a morphism with
  invertible cotangent map.
* `TauCeti.AlgebraicGeometry.NegLogKodaira`: vanishing of all positive twisted plurigenera.

## References

* H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992,
  §2, Definition 2.1 and Properties 2.2 (b), (c).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace
open Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R]

section Sections

variable (X : Scheme.{u}) [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]
  {E : X.IdealSheafData} (hE : E.IsEffectiveCartier)

/-- The **`m`-pluriforms** of a smooth scheme `X` over `Spec R` with poles along an effective
Cartier divisor `E`: the global sections of the `m`-th tensor power `ω_{X/R}(E)^{⊗m}` of the
twisted canonical line. They form a module over the regular functions on `X`, and hence over
`R`. -/
abbrev pluriformSections (m : ℕ) : Type u :=
  Γ(TauCeti.tensorPow (logCanonical R X hE).obj m, ⊤)

/-- **Pluriforms of degree zero** are the regular functions on `X`: the zeroth tensor power is
the structure sheaf. -/
def pluriformSectionsZeroEquiv : pluriformSections R X hE 0 ≃ₗ[Γ(X, ⊤)] Γ(X, ⊤) :=
  -- The monoidal unit of `X.Modules` is the structure sheaf `SheafOfModules.unit`, whose module
  -- of sections over `⊤` is `Γ(X, ⊤)` acting on itself.
  LinearEquiv.refl _ _

/-- `pluriformSectionsZeroEquiv` is the identity on underlying sections. -/
lemma pluriformSectionsZeroEquiv_apply (s : pluriformSections R X hE 0) :
    pluriformSectionsZeroEquiv R X hE s = s :=
  (rfl)

/-- The inverse of `pluriformSectionsZeroEquiv` is the identity on underlying sections. -/
lemma pluriformSectionsZeroEquiv_symm_apply (r : Γ(X, ⊤)) :
    (pluriformSectionsZeroEquiv R X hE).symm r = r :=
  (rfl)

/-- A nonempty scheme has a nonzero pluriform of degree zero, the constant function `1`. -/
instance nontrivial_pluriformSections_zero [Nonempty X] :
    Nontrivial (pluriformSections R X hE 0) :=
  (pluriformSectionsZeroEquiv R X hE).symm.injective.nontrivial

/-- **Pluriforms of degree one** are the global sections of the twisted canonical line, through
the right unitor `ω_{X/R}(E) ⊗ 𝒪_X ≅ ω_{X/R}(E)`. -/
def pluriformSectionsOneEquiv :
    pluriformSections R X hE 1 ≃ₗ[Γ(X, ⊤)] Γ((logCanonical R X hE).obj, ⊤) :=
  sectionsLinearEquiv (ρ_ _) ⊤

/-- `pluriformSectionsOneEquiv` is the component of the right unitor. -/
lemma pluriformSectionsOneEquiv_apply (s : pluriformSections R X hE 1) :
    pluriformSectionsOneEquiv R X hE s = (ρ_ (logCanonical R X hE).obj).hom.app ⊤ s :=
  sectionsLinearEquiv_apply _ _ _

/-- The inverse of `pluriformSectionsOneEquiv` tensors a section with the constant function `1`. -/
lemma pluriformSectionsOneEquiv_symm_apply (s : Γ((logCanonical R X hE).obj, ⊤)) :
    (pluriformSectionsOneEquiv R X hE).symm s =
      tmulRight (logCanonical R X hE).obj (L := 𝟙_ X.Modules) (1 : Γ(X, ⊤)) s :=
  (sectionsLinearEquiv_symm_apply _ _ _).trans (rightUnitor_inv_app_eq_tmulRight _ s)

/-- The nonvanishing locus of a pluriform of degree one is that of the corresponding section of
the twisted canonical line. -/
lemma nonvanishingLocus_pluriformSectionsOneEquiv (s : pluriformSections R X hE 1) :
    (logCanonical R X hE).obj.nonvanishingLocus (pluriformSectionsOneEquiv R X hE s) =
      (TauCeti.tensorPow (logCanonical R X hE).obj 1).nonvanishingLocus s := by
  rw [pluriformSectionsOneEquiv_apply, nonvanishingLocus_hom_app]

/-! ### Multiplication -/

/-- **Multiplication of pluriforms.** The product of an `m`-pluriform `s` and an `n`-pluriform
`t` is the `(n + m)`-pluriform `s ⊗ t`, through the block decomposition
`ω^{⊗m} ⊗ ω^{⊗n} ≅ ω^{⊗(n + m)}` (`TauCeti.tensorPowAddIso`). It is bilinear over the regular
functions on `X`. -/
def pluriformMul (m n : ℕ) :
    pluriformSections R X hE m →ₗ[Γ(X, ⊤)] pluriformSections R X hE n →ₗ[Γ(X, ⊤)]
      pluriformSections R X hE (n + m) :=
  (TensorProduct.mk Γ(X, ⊤) _ _).compr₂
    ((TauCeti.tensorPowAddIso (logCanonical R X hE).obj m n).hom.appₗ ⊤ ∘ₗ
      (Functor.LaxMonoidal.μ (sectionsFunctor ⊤) _ _).hom)

variable {R X hE}

/-- The product of pluriforms is the image of `s ⊗ t` under the block decomposition. -/
lemma pluriformMul_apply {m n : ℕ} (s : pluriformSections R X hE m)
    (t : pluriformSections R X hE n) :
    pluriformMul R X hE m n s t =
      (TauCeti.tensorPowAddIso (logCanonical R X hE).obj m n).hom.app ⊤
        (tmulRight (TauCeti.tensorPow (logCanonical R X hE).obj m) t s) := by
  rw [tmulRight_apply, pluriformMul, LinearMap.compr₂_apply, TensorProduct.mk_apply]
  exact Hom.appₗ_apply _ _ _

/-- Multiplying by a pluriform of degree zero is multiplication by the corresponding regular
function. -/
lemma pluriformMul_pluriformSectionsZeroEquiv_symm {n : ℕ} (r : Γ(X, ⊤))
    (t : pluriformSections R X hE n) :
    pluriformMul R X hE 0 n ((pluriformSectionsZeroEquiv R X hE).symm r) t = r • t := by
  rw [pluriformMul_apply, pluriformSectionsZeroEquiv_symm_apply, TauCeti.tensorPowAddIso_zero]
  -- The zeroth tensor power `TauCeti.tensorPow ω 0` is the monoidal unit by definition, so `r`
  -- is a section of `𝟙_ X.Modules` and the left unitor applies.
  exact leftUnitor_hom_app_tmulRight r t

/-- **The product vanishes nowhere exactly where both factors vanish nowhere.** -/
@[simp]
theorem nonvanishingLocus_pluriformMul {m n : ℕ} (s : pluriformSections R X hE m)
    (t : pluriformSections R X hE n) :
    (TauCeti.tensorPow (logCanonical R X hE).obj (n + m)).nonvanishingLocus
        (pluriformMul R X hE m n s t) =
      (TauCeti.tensorPow (logCanonical R X hE).obj m).nonvanishingLocus s ⊓
        (TauCeti.tensorPow (logCanonical R X hE).obj n).nonvanishingLocus t := by
  rw [pluriformMul_apply, nonvanishingLocus_hom_app, nonvanishingLocus_tmulRight]

/-- **Pluriforms on a reduced irreducible scheme have no zero divisors**: the product of two
nonzero pluriforms is nonzero, as for sections of any invertible sheaves (`tmulRight_ne_zero`). -/
theorem pluriformMul_ne_zero [IsReduced X] [IrreducibleSpace X] {m n : ℕ}
    {s : pluriformSections R X hE m} {t : pluriformSections R X hE n} (hs : s ≠ 0) (ht : t ≠ 0) :
    pluriformMul R X hE m n s t ≠ 0 := by
  rw [pluriformMul_apply, Ne, ← nonvanishingLocus_eq_bot_iff, nonvanishingLocus_hom_app,
    nonvanishingLocus_eq_bot_iff]
  exact tmulRight_ne_zero hs ht

end Sections

/-! ### Pullback -/

section TensorPowPullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {L : InvertibleSheaf Y} {M : InvertibleSheaf X}
  (e : (InvertibleSheaf.pullback f).obj L ≅ M)

/-- The `m`-th tensor power of an identification `e : f^* L ≅ M` of line bundles, as an isomorphism
`f^* (L^{⊗m}) ≅ M^{⊗m}`: pullback of line bundles commutes with tensor powers
(`CategoryTheory.Functor.mapTensorPowIso`), and carries `L` to `M` by `e`. -/
def pullbackTensorPowIsoOfIso (m : ℕ) :
    (Scheme.Modules.pullback f).obj (TauCeti.tensorPow L.obj m) ≅ TauCeti.tensorPow M.obj m :=
  (SheafOfModules.isInvertible X).ι.mapIso
    ((InvertibleSheaf.pullback f).mapIso (InvertibleSheaf.objTensorPowIso _ m) ≪≫
      (InvertibleSheaf.pullback f).mapTensorPowIso _ m ≪≫
      TauCeti.tensorPowMapIso e m ≪≫
      (InvertibleSheaf.objTensorPowIso _ m).symm)

/-- `pullbackTensorPowIsoOfIso f e m` commutes pullback with the `m`-th tensor power and then
applies the `m`-th tensor power of `e`, read through the identifications
`InvertibleSheaf.objTensorPowIso`. -/
lemma pullbackTensorPowIsoOfIso_def (m : ℕ) :
    pullbackTensorPowIsoOfIso f e m =
      (SheafOfModules.isInvertible X).ι.mapIso
        ((InvertibleSheaf.pullback f).mapIso (InvertibleSheaf.objTensorPowIso _ m) ≪≫
          (InvertibleSheaf.pullback f).mapTensorPowIso _ m ≪≫
          TauCeti.tensorPowMapIso e m ≪≫
          (InvertibleSheaf.objTensorPowIso _ m).symm) :=
  (rfl)

variable [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [f.IsOver (Spec (.of R))]

/-- **Pullback of sections of tensor powers along an identification of line bundles.** For a
morphism `f : X ⟶ Y` over `Spec R` and `e : f^* L ≅ M`, a global section of `L^{⊗m}` pulls back
to a global section of `M^{⊗m}`: its pullback as a section, transported by
`pullbackTensorPowIsoOfIso`. -/
def pullbackTensorPowSectionsOfIso (m : ℕ) :
    Γ(TauCeti.tensorPow L.obj m, ⊤) →ₗ[R] Γ(TauCeti.tensorPow M.obj m, ⊤) where
  toFun s := (pullbackTensorPowIsoOfIso f e m).hom.app ⊤
    (f.pullbackSectionsLE (TauCeti.tensorPow L.obj m) ⊤ ⊤ f.preimage_top.ge s)
  map_add' s t := by
    rw [map_add, map_add]
  map_smul' r s := by
    have h := Scheme.baseRingToStructurePresheaf_app_comp_appLE_of_isOver_apply R f
      f.preimage_top.ge r
    simp only [Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.hom_ofHom] at h
    rw [base_smul_globalSections, map_smulₛₗ, Hom.app_smul, RingHom.id_apply,
      base_smul_globalSections, h]

/-- The pullback of a section of `L^{⊗m}` along `e : f^* L ≅ M` is its pullback as a section,
transported by `pullbackTensorPowIsoOfIso`. -/
lemma pullbackTensorPowSectionsOfIso_apply {m : ℕ} (s : Γ(TauCeti.tensorPow L.obj m, ⊤)) :
    pullbackTensorPowSectionsOfIso R f e m s =
      (pullbackTensorPowIsoOfIso f e m).hom.app ⊤
        (f.pullbackSectionsLE (TauCeti.tensorPow L.obj m) ⊤ ⊤ f.preimage_top.ge s) :=
  (rfl)

/-- **The nonvanishing locus of a pulled-back section is the preimage** of the nonvanishing locus
of the section. -/
@[simp]
theorem nonvanishingLocus_pullbackTensorPowSectionsOfIso {m : ℕ}
    (s : Γ(TauCeti.tensorPow L.obj m, ⊤)) :
    (TauCeti.tensorPow M.obj m).nonvanishingLocus (pullbackTensorPowSectionsOfIso R f e m s) =
      f ⁻¹ᵁ (TauCeti.tensorPow L.obj m).nonvanishingLocus s := by
  rw [pullbackTensorPowSectionsOfIso_apply, nonvanishingLocus_hom_app,
    Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]

end TensorPowPullback

section Pullback

variable {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of R))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of R))] [IsIso (cotangentMap R f)]
  {E : Y.IdealSheafData} (hE : E.IsEffectiveCartier) (hE' : (E.comap f).IsEffectiveCartier)

/-- **Pullback of pluriforms** along a morphism `f : X ⟶ Y` over `Spec R` whose cotangent map is an
isomorphism, such as an open immersion or an isomorphism, when `f⁻¹ E` is effective Cartier: the
pullback of sections of `ω_{Y/R}(E)^{⊗m}` along the comparison `pullbackLogCanonicalIso` of
twisted canonical lines (`pullbackTensorPowSectionsOfIso`). For an open immersion this is
restriction of pluriforms to an open subscheme. -/
def pluriformPullback (m : ℕ) :
    pluriformSections R Y hE m →ₗ[R] pluriformSections R X hE' m :=
  pullbackTensorPowSectionsOfIso R f (pullbackLogCanonicalIso R f hE hE') m

/-- The pullback of a pluriform is its pullback as a section, transported by
`pullbackTensorPowIsoOfIso` for `pullbackLogCanonicalIso`. -/
lemma pluriformPullback_apply {m : ℕ} (s : pluriformSections R Y hE m) :
    pluriformPullback R f hE hE' m s =
      (pullbackTensorPowIsoOfIso f (pullbackLogCanonicalIso R f hE hE') m).hom.app ⊤
        (f.pullbackSectionsLE (TauCeti.tensorPow (logCanonical R Y hE).obj m) ⊤ ⊤
          f.preimage_top.ge s) :=
  (rfl)

/-- **The nonvanishing locus of a pulled-back pluriform is the preimage** of the nonvanishing
locus of the pluriform. -/
@[simp]
theorem nonvanishingLocus_pluriformPullback {m : ℕ} (s : pluriformSections R Y hE m) :
    (TauCeti.tensorPow (logCanonical R X hE').obj m).nonvanishingLocus
        (pluriformPullback R f hE hE' m s) =
      f ⁻¹ᵁ (TauCeti.tensorPow (logCanonical R Y hE).obj m).nonvanishingLocus s :=
  nonvanishingLocus_pullbackTensorPowSectionsOfIso R f _ s

/-- **Pullback to a dense open is injective.** If `f` is dominant and `Y` is reduced, a nonzero
pluriform on `Y` pulls back to a nonzero pluriform on `X`, as for sections of any invertible sheaf
(`Scheme.Hom.pullbackSections_injective_of_isDominant`). In particular, on a reduced irreducible
scheme, restriction of pluriforms to a nonempty open subscheme is injective. -/
theorem injective_pluriformPullback [IsReduced Y] [IsDominant f] (m : ℕ) :
    Function.Injective (pluriformPullback R f hE hE' m) := by
  refine (ConcreteCategory.bijective_of_isIso
    ((pullbackTensorPowIsoOfIso f (pullbackLogCanonicalIso R f hE hE') m).hom.app
      ⊤)).injective.comp ?_
  rw [funext (f.pullbackSectionsLE_top _)]
  exact f.pullbackSections_injective_of_isDominant ⊤

/-- **Pullback along an isomorphism is bijective.** An isomorphism is an open immersion onto the
whole target, over which pulling back sections is bijective. -/
theorem bijective_pluriformPullback [IsIso f] (m : ℕ) :
    Function.Bijective (pluriformPullback R f hE hE' m) := by
  refine (ConcreteCategory.bijective_of_isIso
    ((pullbackTensorPowIsoOfIso f (pullbackLogCanonicalIso R f hE hE') m).hom.app ⊤)).comp ?_
  rw [funext (f.pullbackSectionsLE_top _)]
  exact f.bijective_pullbackSections_of_le_opensRange _ ⊤ (Scheme.Hom.opensRange_of_isIso f).ge

/-- An isomorphism of pairs identifies their pluriforms of each degree. -/
def pluriformPullbackEquivOfIsIso [IsIso f] (m : ℕ) :
    pluriformSections R Y hE m ≃ₗ[R] pluriformSections R X hE' m :=
  .ofBijective (pluriformPullback R f hE hE' m) (bijective_pluriformPullback R f hE hE' m)

/-- The identification of pluriforms along an isomorphism is the pullback. -/
@[simp]
lemma pluriformPullbackEquivOfIsIso_apply [IsIso f] {m : ℕ} (s : pluriformSections R Y hE m) :
    pluriformPullbackEquivOfIsIso R f hE hE' m s = pluriformPullback R f hE hE' m s :=
  (rfl)

end Pullback

/-! ### The negative condition -/

section NegLogKodaira

variable (X : Scheme.{u}) [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]
  {E : X.IdealSheafData} (hE : E.IsEffectiveCartier)

/-- **Vanishing of all positive twisted plurigenera**: the pair `(X, E)` has no nonzero
`m`-pluriform with poles along `E` for any `m > 0`. For a reduced strict normal-crossing divisor
on a smooth proper variety this is the condition that the logarithmic Kodaira dimension of
`X ∖ E` is `-∞`. Degree zero is excluded, since `1` is a nonzero `0`-pluriform on every nonempty
scheme. -/
def NegLogKodaira : Prop :=
  ∀ m : ℕ, 0 < m → ∀ s : pluriformSections R X hE m, s = 0

variable {R X hE}

/-- `NegLogKodaira` is the vanishing of every positive-degree pluriform. -/
lemma negLogKodaira_iff :
    NegLogKodaira R X hE ↔ ∀ m : ℕ, 0 < m → ∀ s : pluriformSections R X hE m, s = 0 :=
  Iff.rfl

/-- `NegLogKodaira` says that each positive-degree module of pluriforms is zero. -/
lemma negLogKodaira_iff_subsingleton :
    NegLogKodaira R X hE ↔ ∀ m : ℕ, 0 < m → Subsingleton (pluriformSections R X hE m) := by
  exact forall₂_congr fun m _ ↦ (subsingleton_iff_forall_eq 0).symm

/-- Under `NegLogKodaira`, every pluriform of positive degree vanishes. -/
lemma NegLogKodaira.eq_zero (h : NegLogKodaira R X hE) {m : ℕ} (hm : 0 < m)
    (s : pluriformSections R X hE m) : s = 0 :=
  h m hm s

/-- `NegLogKodaira` fails exactly when some positive degree has a nonzero pluriform. -/
lemma not_negLogKodaira_iff :
    ¬NegLogKodaira R X hE ↔ ∃ m : ℕ, 0 < m ∧ ∃ s : pluriformSections R X hE m, s ≠ 0 := by
  simp only [negLogKodaira_iff, not_forall, exists_prop]

/-- **One nonzero positive pluriform rules out `NegLogKodaira`.** -/
lemma not_negLogKodaira_of_ne_zero {m : ℕ} (hm : 0 < m) {s : pluriformSections R X hE m}
    (hs : s ≠ 0) : ¬NegLogKodaira R X hE :=
  fun h ↦ hs (h.eq_zero hm s)

/-- **A trivial twisted canonical line rules out `NegLogKodaira`.** If `ω_{X/R}(E)` has trivial
class in the Picard group and `X` is nonempty, then `ω_{X/R}(E)` has a nowhere-vanishing global
section, which is a nonzero `1`-pluriform. Classically the twisted canonical line is trivial for
an elliptic curve with empty boundary and for the projective line with boundary `{0, ∞}`. -/
theorem not_negLogKodaira_of_mk_logCanonical_eq_one [Nonempty X]
    (h : LineBundleClass.mk (logCanonical R X hE) = 1) : ¬NegLogKodaira R X hE := by
  -- The basic open set of the function `1` is a nonvanishing locus of a global section.
  obtain ⟨s, hs⟩ : X.basicOpen (1 : Γ(X, ⊤)) ∈
      Set.range ((logCanonical R X hE).obj.nonvanishingLocus (U := ⊤)) := by
    rw [InvertibleSheaf.range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one h]
    exact ⟨1, rfl⟩
  refine not_negLogKodaira_of_ne_zero one_pos
    (s := (pluriformSectionsOneEquiv R X hE).symm s) fun h0 ↦ ?_
  have hlocus := nonvanishingLocus_pluriformSectionsOneEquiv R X hE
    ((pluriformSectionsOneEquiv R X hE).symm s)
  rw [LinearEquiv.apply_symm_apply, hs, Scheme.basicOpen_one, h0, nonvanishingLocus_zero] at hlocus
  exact (Opens.ne_bot_iff_nonempty ⊤).mpr ⟨Nonempty.some ‹_›, trivial⟩ hlocus

section Pullback

variable {Y : Scheme.{u}} [Y.Over (Spec (.of R))] [Smooth (Y ↘ Spec (.of R))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of R))] [IsIso (cotangentMap R f)]
  {D : Y.IdealSheafData} (hD : D.IsEffectiveCartier) (hD' : (D.comap f).IsEffectiveCartier)

/-- **`NegLogKodaira` passes from a dense open.** If `f : X ⟶ Y` has invertible cotangent map and
is dominant, `Y` is reduced, and `(X, f⁻¹ D)` satisfies `NegLogKodaira`, then so does `(Y, D)`:
pullback of pluriforms is injective. -/
theorem NegLogKodaira.of_isDominant [IsReduced Y] [IsDominant f]
    (h : NegLogKodaira R X hD') : NegLogKodaira R Y hD :=
  fun m hm s ↦ injective_pluriformPullback R f hD hD' m <| by
    rw [h.eq_zero hm (pluriformPullback R f hD hD' m s), map_zero]

/-- **`NegLogKodaira` is invariant under isomorphisms of pairs.** -/
theorem negLogKodaira_iff_of_isIso [IsIso f] :
    NegLogKodaira R X hD' ↔ NegLogKodaira R Y hD := by
  simp only [negLogKodaira_iff_subsingleton]
  exact forall₂_congr fun m _ ↦ (pluriformPullbackEquivOfIsIso R f hD hD' m).subsingleton_congr.symm

end Pullback

end NegLogKodaira

end

end TauCeti.AlgebraicGeometry
