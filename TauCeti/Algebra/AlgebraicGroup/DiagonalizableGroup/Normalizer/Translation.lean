/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Algebra.Group.Action.End
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.PointCharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.GroupTheory.SemidirectProduct

/-!
# The normalizer of a torus modulo integral points: translations and the Weyl group

Let `T = D(X)` be a closed diagonalizable subgroup of an affine group `G` over a commutative ring
`R` with connected spectrum, and suppose that `T` is its own centralizer, such as a split maximal
torus of a reductive group. Let `N` be its normalizer and `W` its Weyl group, and let
`Y = Hom(X, ℤ)` be the group of cocharacters of `T`.
Let `B` be an `R`-algebra with connected spectrum, `u` a unit of `B`, and `B₀ → B` an injective
homomorphism of `R`-algebras such that every unit of `B` is `u ^ n v` for a unique integer `n` and a
unique unit `v` of `B₀`. The points `λ(u) ∈ T(B)`, for `λ ∈ Y`, and the points of `N` over the base
give an isomorphism

  `N(B) / T(B₀) ≃ Y ⋊ W`,

if `N(B)` acts on the characters through `W`. The main cases are `R[t] → R[t, t⁻¹]` and
`R⟦t⟧ → R⸨t⸩` with `u = t`. The translations are all cocharacters of `T`, central directions
included. For a split maximal torus of a reductive group, `Y ⋊ W` is the extended affine Weyl group
of the root datum. This identification is not proved here.

The assumption on units is expressed by a homomorphism `ord : Bˣ →* Multiplicative ℤ` with
`ord u = 1` whose kernel is the image of the units of `B₀`.

The group `W` acts on `Y` by `w • ψ = ψ ∘ w⁻¹`, so that `n λ(u) n⁻¹ = (w • λ)(u)` for a point `n` of
the normalizer which acts on the characters by `w`. The multiplication of `Y ⋊ W` is
`(λ, w) (μ, v) = (λ + w • μ, w v)`. The class of `λ(u) n` corresponds to `(λ, w)`.

## Main definitions

* `BialgHom.integralTorusPoints`: the image of `T(B₀)` in `N(B)`, a normal subgroup.
* `BialgHom.cocharacterPoint`: the homomorphism `λ ↦ λ(u)` from `Y` to `N(B)`.
* `BialgHom.constantNormalizerPoint`: the homomorphism from the points of `N` over the base to
  `N(B)`.
* `BialgHom.normalizerQuotientTranslationEquiv`: the isomorphism `N(B) / T(B₀) ≃ Y ⋊ W`.
* `BialgHom.normalizerQuotientMap`: the homomorphism `N(B) / T(B₀) → N(B') / T(B₀')` induced by a
  homomorphism `B → B'` of coefficient algebras which maps `B₀` to `B₀'`.

## Main results

* `BialgHom.constantNormalizerPoint_mul_cocharacterPoint`: `n λ(u) n⁻¹ = (w • λ)(u)`.
* `BialgHom.normalizerQuotientTranslationEquiv_mk`: the class of `λ(u) n` corresponds to `(λ, w)`.
* `BialgHom.normalizerQuotientTranslationEquiv_mk_of_mapDomain_eq`: the class of a point `t` of `T`
  corresponds to the cocharacter `ord ∘ t`.
* `BialgHom.normalizerQuotientTranslationEquiv_normalizerQuotientMap`: compatibility with a
  homomorphism of coefficient algebras which preserves `u` and the integral points.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §1.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv

namespace BialgHom

noncomputable section

universe u v w

variable {R H X : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  {π : H →ₐc[R] MonoidAlgebra R X} (hπ : Function.Surjective π) {B : CommAlgCat.{u} R}
  {B₀ : Type v} [CommRing B₀] [Algebra R B₀] (i : B₀ →ₐ[R] B)

/-! ### Integral points of the torus -/

/-- The image in `N(B)` of the points over `B₀` of the closed diagonalizable subgroup `T`, for a
homomorphism `i : B₀ → B`. Here `N` is the normalizer of `T`. -/
def integralTorusPoints : Subgroup (π.universalNormalizerPoints B) :=
  ((CommHopfAlgCat.quotientPointsSubgroup (.of R H) (HopfIdeal.kerOfSurjective π hπ)
    (.of R B₀)).map (AlgHom.mapValue i)).subgroupOf (π.universalNormalizerPoints B)

/-- A point of the normalizer is an integral point of the torus if and only if it is the image of a
point of `T` over `B₀`. -/
theorem mem_integralTorusPoints_iff {n : π.universalNormalizerPoints B} :
    n ∈ integralTorusPoints hπ i ↔ ∃ t : WithConv (MonoidAlgebra R X →ₐ[R] B₀),
      π.mapDomain (AlgHom.mapValue i t) = n := by
  rw [integralTorusPoints, Subgroup.mem_subgroupOf,
    HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π hπ]
  simp only [Subgroup.mem_map, MonoidHom.mem_range, exists_exists_eq_and, mapDomain_mapValue_apply]

/-- If the spectrum of `B` is connected, then the integral points of `T` form a normal subgroup of
the points of the normalizer: these act on `T` through automorphisms of the characters. -/
instance normal_integralTorusPoints [ConnectedSpace (PrimeSpectrum B)] :
    (integralTorusPoints hπ i).Normal where
  conj_mem n hn m := by
    obtain ⟨t, ht⟩ := (mem_integralTorusPoints_iff hπ i).mp hn
    refine (mem_integralTorusPoints_iff hπ i).mpr
      ⟨pointsMap (universalNormalizerCharacterHom hπ B m⁻¹).toMonoidHom t, ?_⟩
    have h := (conjugatesBy_universalNormalizerCharacterHom hπ m).mul_mapDomain
      (AlgHom.mapValue i t)
    have hm := DFunLike.congr_fun (mapValue_pointsMap (R := R)
      (universalNormalizerCharacterHom hπ B m⁻¹).toMonoidHom i) t
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at hm
    rw [← hm, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← ht, h, mul_inv_cancel_right]

variable {i} {ord : Bˣ →* Multiplicative ℤ} (hi : Function.Injective i)
  (hord : ord.ker = (Units.map (i : B₀ →* B)).range)

include hi hord in
/-- If `i : B₀ → B` is injective and the kernel of `ord : Bˣ →* Multiplicative ℤ` is the image of
the units of `B₀`, then a point of `T` over `B` is integral if and only if `ord` is trivial on its
values at all characters. -/
theorem mem_integralTorusPoints_iff_forall_ord_eq_one {n : π.universalNormalizerPoints B}
    {t : WithConv (MonoidAlgebra R X →ₐ[R] B)} (hn : π.mapDomain t = n) :
    n ∈ integralTorusPoints hπ i ↔ ∀ χ, ord (pointsMulEquiv t χ) = 1 := by
  -- The map on units in `pointsMulEquiv_mapValue`, as a map given by `i`.
  have hmap (s : WithConv (MonoidAlgebra R X →ₐ[R] B₀)) (χ : X) :
      pointsMulEquiv (AlgHom.mapValue i s) χ = Units.map (i : B₀ →* B) (pointsMulEquiv s χ) := by
    rw [pointsMulEquiv_mapValue, MonoidHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom]
  rw [mem_integralTorusPoints_iff, ← hn]
  constructor
  · rintro ⟨s, hs⟩ χ
    rw [← mapDomain_injective_of_surjective π hπ hs, ← MonoidHom.mem_ker, hord, hmap]
    exact ⟨_, rfl⟩
  · intro h
    -- Lift the character of `t` along the injective homomorphism of units.
    have h' (χ : X) : pointsMulEquiv t χ ∈ Set.range (Units.map (i : B₀ →* B)) :=
      Set.mem_range.mpr <| MonoidHom.mem_range.mp <| hord ▸ (MonoidHom.mem_ker.mpr (h χ))
    have hinj : Function.Injective (Units.map (i : B₀ →* B)) :=
      Units.map_injective (by rwa [MonoidHom.coe_ofClass])
    refine ⟨(pointsMulEquiv (R := R)).symm
      ((pointsMulEquiv t).codLift (Units.map (i : B₀ →* B)) hinj h'), congrArg _ ?_⟩
    refine (pointsMulEquiv (R := R)).injective (MonoidHom.ext fun χ ↦ ?_)
    rw [hmap, MulEquiv.apply_symm_apply, MonoidHom.comp_codLift_apply]

/-! ### Translations and constant points -/

variable (π) in
/-- The points `λ(u)` of the normalizer of `T`, for the cocharacters `λ` of `T` and a fixed unit
`u`. -/
def cocharacterPoint (u : Bˣ) : (X →* Multiplicative ℤ) →* π.universalNormalizerPoints B where
  toFun ψ := ⟨Cocharacter.pointsHom B (π.cocharacter ψ) u, by
    rw [pointsHom_cocharacter]
    exact mapDomain_mem_universalNormalizerPoints π B _⟩
  map_one' := Subtype.ext (pointsHom_cocharacter_one π u)
  map_mul' ψ ψ' := Subtype.ext (pointsHom_cocharacter_mul π ψ ψ' u)

@[simp]
theorem coe_cocharacterPoint (u : Bˣ) (ψ : X →* Multiplicative ℤ) :
    (cocharacterPoint π u ψ : WithConv (H →ₐ[R] B)) =
      Cocharacter.pointsHom B (π.cocharacter ψ) u :=
  (rfl)

variable (B) in
/-- The points over `R` of the normalizer of `T`, as constant points over an `R`-algebra `B`. -/
def constantNormalizerPoint : normalizerPoints π hπ →* π.universalNormalizerPoints B :=
  ((AlgHom.mapValue (Algebra.ofId R B)).comp (normalizerPoints π hπ).subtype).codRestrict _
    fun g ↦ mapValue_mem_universalNormalizerPoints π (A := .of R R) _ <|
      (universalNormalizerPoints_base_eq_normalizerPoints π hπ).ge g.property

@[simp]
theorem coe_constantNormalizerPoint (g : normalizerPoints π hπ) :
    (constantNormalizerPoint hπ B g : WithConv (H →ₐ[R] B)) =
      AlgHom.mapValue (Algebra.ofId R B) g :=
  (rfl)

/-- A homomorphism `f` of coefficient algebras maps the point `λ(u)` to `λ(f(u))`. -/
@[simp]
theorem universalNormalizerPointsMap_cocharacterPoint {B' : CommAlgCat.{u} R} (f : B →ₐ[R] B')
    (u : Bˣ) (ψ : X →* Multiplicative ℤ) :
    universalNormalizerPointsMap π f (cocharacterPoint π u ψ) =
      cocharacterPoint π (Units.map (f : B →* B') u) ψ :=
  Subtype.ext <| by
    rw [coe_universalNormalizerPointsMap, coe_cocharacterPoint, coe_cocharacterPoint,
      Cocharacter.mapValue_pointsHom, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
      AlgHom.toRingHom_toMonoidHom]

/-- A homomorphism of coefficient algebras maps constant points to constant points. -/
@[simp]
theorem universalNormalizerPointsMap_constantNormalizerPoint {B' : CommAlgCat.{u} R}
    (f : B →ₐ[R] B') (g : normalizerPoints π hπ) :
    universalNormalizerPointsMap π f (constantNormalizerPoint hπ B g) =
      constantNormalizerPoint hπ B' g :=
  Subtype.ext <| by
    rw [coe_universalNormalizerPointsMap, coe_constantNormalizerPoint, coe_constantNormalizerPoint,
      AlgHom.mapValue_mapValue, Subsingleton.elim (f.comp (Algebra.ofId R B)) (Algebra.ofId R B')]

section Connected

variable [ConnectedSpace (PrimeSpectrum B)]

/-- The points `λ(u)` act trivially on the characters. -/
@[simp]
theorem universalNormalizerCharacterHom_cocharacterPoint (u : Bˣ) (ψ : X →* Multiplicative ℤ) :
    universalNormalizerCharacterHom hπ B (cocharacterPoint π u ψ) = 1 :=
  universalNormalizerCharacterHom_eq_one_of_mapDomain_eq hπ
    ((pointsHom_cocharacter π ψ u).symm.trans (coe_cocharacterPoint u ψ).symm)

variable [ConnectedSpace (PrimeSpectrum R)]

/-- A constant point acts on the characters as over the base. -/
@[simp]
theorem universalNormalizerCharacterHom_constantNormalizerPoint (g : normalizerPoints π hπ) :
    universalNormalizerCharacterHom hπ B (constantNormalizerPoint hπ B g) =
      normalizerCharacterHom π hπ g := by
  rw [universalNormalizerCharacterHom_eq_iff, coe_constantNormalizerPoint, ← map_inv]
  simpa using (conjugatesBy_normalizerCharacterHom hπ g⁻¹).mapValue (Algebra.ofId R B)

omit [ConnectedSpace (PrimeSpectrum B)] in
/-- **Conjugating a translation.** A constant point `n` which acts on the characters through `w`
satisfies `n λ(u) n⁻¹ = (w • λ)(u)`, where `w • λ = λ ∘ w⁻¹`. -/
theorem constantNormalizerPoint_mul_cocharacterPoint (g : normalizerPoints π hπ) (u : Bˣ)
    (ψ : X →* Multiplicative ℤ) :
    constantNormalizerPoint hπ B g * cocharacterPoint π u ψ =
      cocharacterPoint π u
          ((normalizerCharacterHom π hπ).dualAction (Multiplicative ℤ) g ψ) *
        constantNormalizerPoint hπ B g := by
  have h := ((conjugatesBy_normalizerCharacterHom hπ g).mapValue
    (Algebra.ofId R B)).mul_pointsHom_cocharacter ψ u
  have hψ : (normalizerCharacterHom π hπ).dualAction (Multiplicative ℤ) g ψ =
      ψ.comp (normalizerCharacterHom π hπ g⁻¹).toMonoidHom := by
    ext χ
    simp
  exact Subtype.ext (by simpa [hψ] using h)

end Connected

/-! ### The quotient by the integral points -/

section Quotient

variable [ConnectedSpace (PrimeSpectrum B)]
  (hZ : centralizerHopfIdeal π = HopfIdeal.kerOfSurjective π hπ)

variable (i) in
/-- The action on the characters of the classes modulo the integral points of `T`. -/
def quotientCharacterHom :
    π.universalNormalizerPoints B ⧸ integralTorusPoints hπ i →* MulAut X :=
  QuotientGroup.lift _ (universalNormalizerCharacterHom hπ B) fun n hn ↦ by
    obtain ⟨t, ht⟩ := (mem_integralTorusPoints_iff hπ i).mp hn
    exact MonoidHom.mem_ker.mpr (universalNormalizerCharacterHom_eq_one_of_mapDomain_eq hπ ht)

@[simp]
theorem quotientCharacterHom_mk (n : π.universalNormalizerPoints B) :
    quotientCharacterHom hπ i (n : π.universalNormalizerPoints B ⧸ integralTorusPoints hπ i) =
      universalNormalizerCharacterHom hπ B n :=
  (rfl)

section Map

variable {B' : CommAlgCat.{u} R} [ConnectedSpace (PrimeSpectrum B')] {B₀' : Type w}
  [CommRing B₀'] [Algebra R B₀'] {i' : B₀' →ₐ[R] B'}

/-- The homomorphism `N(B) / T(B₀) → N(B') / T(B₀')` induced by a homomorphism `f : B → B'` of
coefficient algebras which restricts to a homomorphism `f₀ : B₀ → B₀'`. -/
def normalizerQuotientMap (f : B →ₐ[R] B') (f₀ : B₀ →ₐ[R] B₀') (hf : f.comp i = i'.comp f₀) :
    π.universalNormalizerPoints B ⧸ integralTorusPoints hπ i →*
      π.universalNormalizerPoints B' ⧸ integralTorusPoints hπ i' :=
  QuotientGroup.map _ _ (universalNormalizerPointsMap π f) <|
    IsMemLE.le_iff_mem_imp_mem.mpr fun n hn ↦ by
      obtain ⟨t, ht⟩ := (mem_integralTorusPoints_iff hπ i).mp hn
      refine Subgroup.mem_comap.mpr ((mem_integralTorusPoints_iff hπ i').mpr
        ⟨AlgHom.mapValue f₀ t, ?_⟩)
      rw [AlgHom.mapValue_mapValue, ← hf, ← AlgHom.mapValue_mapValue, mapDomain_mapValue_apply, ht,
        coe_universalNormalizerPointsMap]

@[simp]
theorem normalizerQuotientMap_mk (f : B →ₐ[R] B') (f₀ : B₀ →ₐ[R] B₀')
    (hf : f.comp i = i'.comp f₀) (n : π.universalNormalizerPoints B) :
    normalizerQuotientMap hπ f f₀ hf (n : _ ⧸ _) = (universalNormalizerPointsMap π f n : _ ⧸ _) :=
  (rfl)

/-- The action on the characters of a class does not change under a homomorphism of coefficient
algebras. -/
@[simp]
theorem quotientCharacterHom_normalizerQuotientMap (f : B →ₐ[R] B') (f₀ : B₀ →ₐ[R] B₀')
    (hf : f.comp i = i'.comp f₀) (q : π.universalNormalizerPoints B ⧸ integralTorusPoints hπ i) :
    quotientCharacterHom hπ i' (normalizerQuotientMap hπ f f₀ hf q) =
      quotientCharacterHom hπ i q := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
  rw [normalizerQuotientMap_mk, quotientCharacterHom_mk, quotientCharacterHom_mk,
    universalNormalizerCharacterHom_universalNormalizerPointsMap]

end Map

variable [ConnectedSpace (PrimeSpectrum R)]

omit [ConnectedSpace (PrimeSpectrum B)] in
variable (i) in
include hZ in
/-- The integral points of `T` contain the constant points which act trivially on the
characters. -/
private theorem constantNormalizerPoint_mem_integralTorusPoints {g : normalizerPoints π hπ}
    (hg : normalizerCharacterHom π hπ g = 1) :
    constantNormalizerPoint hπ B g ∈ integralTorusPoints hπ i := by
  obtain ⟨t, ht⟩ := (universalNormalizerCharacterHom_eq_one_iff_exists_mapDomain_eq hπ hZ).mp
    ((universalNormalizerCharacterHom_base hπ g).trans hg)
  refine (mem_integralTorusPoints_iff hπ i).mpr ⟨AlgHom.mapValue (Algebra.ofId R B₀) t, ?_⟩
  rw [AlgHom.mapValue_mapValue, mapDomain_mapValue_apply, ht, coe_constantNormalizerPoint]
  congr 2
  exact Subsingleton.elim _ _

variable (i) in
/-- The homomorphism from the Weyl group to `N(B) / T(B₀)` given by constant points. -/
private def weylGroupToQuotient :
    weylGroup π hπ →* π.universalNormalizerPoints B ⧸ integralTorusPoints hπ i :=
  (QuotientGroup.map _ (integralTorusPoints hπ i) (constantNormalizerPoint hπ B) <|
      IsMemLE.le_iff_mem_imp_mem.mpr fun g hg ↦ Subgroup.mem_comap.mpr <|
        constantNormalizerPoint_mem_integralTorusPoints hπ i hZ
          (by rwa [← MonoidHom.mem_ker, ker_normalizerCharacterHom])).comp
    (normalizerQuotientCentralizerEquiv π hπ).symm.toMonoidHom

private theorem weylGroupToQuotient_eq {w : weylGroup π hπ} {g : normalizerPoints π hπ}
    (hg : normalizerCharacterHom π hπ g = w) :
    weylGroupToQuotient hπ i hZ w = (constantNormalizerPoint hπ B g : _ ⧸ _) := by
  have h : (normalizerQuotientCentralizerEquiv π hπ).symm w = (g : _ ⧸ _) :=
    (MulEquiv.symm_apply_eq _).mpr
      (Subtype.ext (by rw [coe_normalizerQuotientCentralizerEquiv_mk, hg]))
  rw [weylGroupToQuotient, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, h, QuotientGroup.map_mk]

variable (i) in
/-- The homomorphism `Y ⋊ W → N(B) / T(B₀)` which sends `(λ, w)` to the class of `λ(u) n`, for
every constant point `n` acting on the characters by `w`. -/
private def translationHom (u : Bˣ) :
    (X →* Multiplicative ℤ) ⋊[(weylGroup π hπ).subtype.dualAction (Multiplicative ℤ)]
        weylGroup π hπ →*
      π.universalNormalizerPoints B ⧸ integralTorusPoints hπ i :=
  SemidirectProduct.lift ((QuotientGroup.mk' _).comp (cocharacterPoint π u))
    (weylGroupToQuotient hπ i hZ) fun w ↦ MonoidHom.ext fun ψ ↦ by
      obtain ⟨g, hg⟩ := (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mp w.property
      have hψ : (weylGroup π hπ).subtype.dualAction (Multiplicative ℤ) w ψ =
          (normalizerCharacterHom π hπ).dualAction (Multiplicative ℤ) g ψ := by
        ext χ
        simp [hg]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        weylGroupToQuotient_eq hπ hZ hg, QuotientGroup.mk'_apply]
      rw [eq_mul_inv_iff_mul_eq, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        constantNormalizerPoint_mul_cocharacterPoint, hψ]

private theorem translationHom_mk (u : Bˣ) (ψ : X →* Multiplicative ℤ) {w : weylGroup π hπ}
    {g : normalizerPoints π hπ} (hg : normalizerCharacterHom π hπ g = w) :
    translationHom hπ i hZ u ⟨ψ, w⟩ =
      ((cocharacterPoint π u ψ * constantNormalizerPoint hπ B g :
        π.universalNormalizerPoints B) : _ ⧸ _) := by
  rw [translationHom, SemidirectProduct.lift_apply, weylGroupToQuotient_eq hπ hZ hg,
    MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.mk_mul]

private theorem quotientCharacterHom_translationHom (u : Bˣ)
    (x : (X →* Multiplicative ℤ) ⋊[(weylGroup π hπ).subtype.dualAction (Multiplicative ℤ)]
      weylGroup π hπ) :
    quotientCharacterHom hπ i (translationHom hπ i hZ u x) = x.right := by
  obtain ⟨ψ, w⟩ := x
  obtain ⟨g, hg⟩ := (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mp w.property
  rw [translationHom_mk hπ hZ u ψ hg, quotientCharacterHom_mk, map_mul,
    universalNormalizerCharacterHom_cocharacterPoint,
    universalNormalizerCharacterHom_constantNormalizerPoint, one_mul, hg]

variable {u : Bˣ} (hu : ord u = .ofAdd 1)

omit [ConnectedSpace (PrimeSpectrum B)] [ConnectedSpace (PrimeSpectrum R)] in
include hu in
/-- If `ord u = 1`, then `ord` sends the value of the point `ψ(u)` at a character `χ` to `ψ χ`. -/
private theorem ord_pointsMulEquiv_cocharPoints (ψ : X →* Multiplicative ℤ) (χ : X) :
    ord (pointsMulEquiv (R := R)
      (cocharPoints ψ ((pointsMulEquiv (R := R)).symm (zpowersHom Bˣ u))) χ) = ψ χ := by
  rw [pointsMulEquiv_cocharPoints_symm_zpowersHom, map_zpow, hu, ← ofAdd_zsmul, pairing_def]
  simp

omit [ConnectedSpace (PrimeSpectrum B)] [ConnectedSpace (PrimeSpectrum R)] in
include hi hord hu in
/-- A point `t` of `T` over `B` agrees with the translation `ψ(u)` up to an integral point if and
only if `ψ = ord ∘ t`. -/
private theorem inv_cocharacterPoint_mul_mem_integralTorusPoints
    {n : π.universalNormalizerPoints B} {t : WithConv (MonoidAlgebra R X →ₐ[R] B)}
    (hn : π.mapDomain t = n) (ψ : X →* Multiplicative ℤ) :
    (cocharacterPoint π u ψ)⁻¹ * n ∈ integralTorusPoints hπ i ↔
      ord.comp (pointsMulEquiv t) = ψ := by
  -- The point `ψ(u)⁻¹ t` of `T`.
  let s := (cocharPoints ψ ((pointsMulEquiv (R := R)).symm (zpowersHom Bˣ u)))⁻¹ * t
  have hs : π.mapDomain s = ((cocharacterPoint π u ψ)⁻¹ * n : π.universalNormalizerPoints B) := by
    simp only [s, map_mul, map_inv, hn, ← pointsHom_cocharacter, Subgroup.coe_mul,
      Subgroup.coe_inv, coe_cocharacterPoint]
  have hord_s (χ : X) : ord (pointsMulEquiv s χ) = (ψ χ)⁻¹ * ord (pointsMulEquiv t χ) := by
    simp only [s, map_mul, map_inv, _root_.mul_apply, inv_apply, ord_pointsMulEquiv_cocharPoints hu]
  rw [mem_integralTorusPoints_iff_forall_ord_eq_one hπ hi hord hs, MonoidHom.ext_iff]
  exact forall_congr' fun χ ↦ by rw [hord_s, inv_mul_eq_one, eq_comm, MonoidHom.comp_apply]

include hi hord hu in
private theorem translationHom_injective : Function.Injective (translationHom hπ i hZ u) := by
  refine (injective_iff_map_eq_one (translationHom hπ i hZ u)).mpr fun x hx ↦ ?_
  have hw : x.right = 1 := Subtype.ext <| by
    rw [← quotientCharacterHom_translationHom (i := i) hπ hZ u x, hx, map_one,
      Subgroup.coe_one]
  obtain ⟨ψ, w⟩ := x
  obtain rfl : w = 1 := hw
  -- The class of `ψ(u)` is trivial, so `ψ` is the order of the trivial point of `T`.
  rw [translationHom_mk hπ hZ u ψ (g := 1) (by simp), map_one, mul_one,
    QuotientGroup.eq_one_iff] at hx
  have hψ := (inv_cocharacterPoint_mul_mem_integralTorusPoints hπ hi hord hu (n := 1)
    (t := 1) (by rw [map_one, Subgroup.coe_one]) ψ).mp (by simpa using hx)
  obtain rfl : ψ = 1 := by rw [← hψ, map_one, MonoidHom.comp_one]
  exact SemidirectProduct.ext (by simp) (by simp)

variable (hW : (universalNormalizerCharacterHom hπ B).range = weylGroup π hπ)

include hi hord hu hW in
private theorem translationHom_surjective : Function.Surjective (translationHom hπ i hZ u) := by
  intro q
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
  -- A constant point `g` with the same action on the characters as `n`.
  have hw : universalNormalizerCharacterHom hπ B n ∈ weylGroup π hπ := hW ▸ ⟨n, rfl⟩
  obtain ⟨g, hg⟩ := (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mp hw
  -- Then `n g⁻¹` is a point `t` of the torus.
  obtain ⟨t, ht⟩ := (universalNormalizerCharacterHom_eq_one_iff_exists_mapDomain_eq hπ hZ
    (n := n * (constantNormalizerPoint hπ B g)⁻¹)).mp (by
      rw [map_mul, map_inv, universalNormalizerCharacterHom_constantNormalizerPoint, hg,
        mul_inv_cancel])
  refine ⟨⟨ord.comp (pointsMulEquiv t), ⟨_, hw⟩⟩, ?_⟩
  have h := (inv_cocharacterPoint_mul_mem_integralTorusPoints hπ hi hord hu ht _).mpr rfl
  rw [translationHom_mk hπ hZ u _ hg, QuotientGroup.mk_mul, QuotientGroup.eq.mpr h,
    ← QuotientGroup.mk_mul, inv_mul_cancel_right]

include hi hord hu hW in
private theorem translationHom_bijective : Function.Bijective (translationHom hπ i hZ u) :=
  ⟨translationHom_injective hπ hi hord hZ hu, translationHom_surjective hπ hi hord hZ hu hW⟩

/-- **The normalizer of a torus modulo integral points is `Y ⋊ W`.** Let `T = D(X)` be a closed
diagonalizable subgroup of `G` which is its own centralizer (`hZ`). Let `i : B₀ → B` be injective
and let `ord : Bˣ →* Multiplicative ℤ` be a homomorphism whose kernel is the image of the units of
`B₀`, with value `1` at `u`. If the points over `B` of the normalizer `N` of `T` act on the
characters through the Weyl group `W` (`hW`), then `N(B) / T(B₀)` is the semidirect product of the
cocharacters `Y = Hom(X, ℤ)` by `W`. The class of `λ(u) n`, for a constant point `n` which acts by
`w`, corresponds to `(λ, w)`. -/
def normalizerQuotientTranslationEquiv :
    π.universalNormalizerPoints B ⧸ integralTorusPoints hπ i ≃*
      (X →* Multiplicative ℤ) ⋊[(weylGroup π hπ).subtype.dualAction (Multiplicative ℤ)]
        weylGroup π hπ :=
  (MulEquiv.ofBijective (translationHom hπ i hZ u)
    (translationHom_bijective hπ hi hord hZ hu hW)).symm

private theorem normalizerQuotientTranslationEquiv_symm_eq_translationHom
    (x : (X →* Multiplicative ℤ) ⋊[(weylGroup π hπ).subtype.dualAction (Multiplicative ℤ)]
      weylGroup π hπ) :
    (normalizerQuotientTranslationEquiv hπ hi hord hZ hu hW).symm x =
      translationHom hπ i hZ u x := by
  rw [normalizerQuotientTranslationEquiv, MulEquiv.symm_symm, MulEquiv.ofBijective_apply]

/-- The element `(λ, w)` corresponds to the class of `λ(u) n`, for every constant point `n` which
acts on the characters by `w`. -/
theorem normalizerQuotientTranslationEquiv_symm_apply (ψ : X →* Multiplicative ℤ)
    {w : weylGroup π hπ} {g : normalizerPoints π hπ} (hg : normalizerCharacterHom π hπ g = w) :
    (normalizerQuotientTranslationEquiv hπ hi hord hZ hu hW).symm ⟨ψ, w⟩ =
      ((cocharacterPoint π u ψ * constantNormalizerPoint hπ B g :
        π.universalNormalizerPoints B) : _ ⧸ _) := by
  rw [normalizerQuotientTranslationEquiv_symm_eq_translationHom, translationHom_mk hπ hZ u ψ hg]

/-- The class of `λ(u) n` corresponds to `(λ, w)`, if the constant point `n` acts on the characters
by `w`. -/
theorem normalizerQuotientTranslationEquiv_mk (ψ : X →* Multiplicative ℤ)
    {w : weylGroup π hπ} {g : normalizerPoints π hπ} (hg : normalizerCharacterHom π hπ g = w) :
    normalizerQuotientTranslationEquiv hπ hi hord hZ hu hW
      ((cocharacterPoint π u ψ * constantNormalizerPoint hπ B g :
        π.universalNormalizerPoints B) : _ ⧸ _) = ⟨ψ, w⟩ :=
  (MulEquiv.eq_symm_apply _).mp
    (normalizerQuotientTranslationEquiv_symm_apply hπ hi hord hZ hu hW ψ hg).symm

/-- The class of `λ(u)` corresponds to the translation by `λ`. -/
@[simp]
theorem normalizerQuotientTranslationEquiv_cocharacterPoint (ψ : X →* Multiplicative ℤ) :
    normalizerQuotientTranslationEquiv hπ hi hord hZ hu hW (cocharacterPoint π u ψ : _ ⧸ _) =
      SemidirectProduct.inl ψ := by
  simpa using normalizerQuotientTranslationEquiv_mk hπ hi hord hZ hu hW ψ (g := 1) (w := 1)
    (by simp)

/-- The class of a constant point `n` corresponds to its action on the characters, as an element of
the Weyl group. -/
@[simp]
theorem normalizerQuotientTranslationEquiv_constantNormalizerPoint (g : normalizerPoints π hπ) :
    normalizerQuotientTranslationEquiv hπ hi hord hZ hu hW
        (constantNormalizerPoint hπ B g : _ ⧸ _) =
      SemidirectProduct.inr ⟨normalizerCharacterHom π hπ g,
        (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mpr ⟨g, rfl⟩⟩ := by
  simpa using normalizerQuotientTranslationEquiv_mk hπ hi hord hZ hu hW 1 (g := g) rfl

/-- The component in the Weyl group is the action on the characters. -/
@[simp]
theorem coe_right_normalizerQuotientTranslationEquiv
    (q : π.universalNormalizerPoints B ⧸ integralTorusPoints hπ i) :
    ((normalizerQuotientTranslationEquiv hπ hi hord hZ hu hW q).right : MulAut X) =
      quotientCharacterHom hπ i q := by
  obtain ⟨x, rfl⟩ := (normalizerQuotientTranslationEquiv hπ hi hord hZ hu hW).symm.surjective q
  rw [MulEquiv.apply_symm_apply, normalizerQuotientTranslationEquiv_symm_eq_translationHom,
    quotientCharacterHom_translationHom]

/-- **The class of a point of the torus.** A point `t` of `T` over `B` corresponds to the
translation by the cocharacter `χ ↦ ord (t χ)`. -/
theorem normalizerQuotientTranslationEquiv_mk_of_mapDomain_eq
    {n : π.universalNormalizerPoints B} {t : WithConv (MonoidAlgebra R X →ₐ[R] B)}
    (hn : π.mapDomain t = n) :
    normalizerQuotientTranslationEquiv hπ hi hord hZ hu hW (n : _ ⧸ _) =
      SemidirectProduct.inl (ord.comp (pointsMulEquiv t)) := by
  rw [← normalizerQuotientTranslationEquiv_cocharacterPoint hπ hi hord hZ hu hW]
  exact congrArg _ (QuotientGroup.eq.mpr
    ((inv_cocharacterPoint_mul_mem_integralTorusPoints hπ hi hord hu hn _).mpr rfl)).symm

/-! ### Change of coefficients -/

section MapValue

variable {B' : CommAlgCat.{u} R} [ConnectedSpace (PrimeSpectrum B')] {B₀' : Type w}
  [CommRing B₀'] [Algebra R B₀'] {i' : B₀' →ₐ[R] B'} (hi' : Function.Injective i')
  {ord' : B'ˣ →* Multiplicative ℤ} (hord' : ord'.ker = (Units.map (i' : B₀' →* B')).range)
  {u' : B'ˣ} (hu' : ord' u' = .ofAdd 1)
  (hW' : (universalNormalizerCharacterHom hπ B').range = weylGroup π hπ)

/-- **Compatibility with a change of coefficients.** Let `f : B → B'` be a homomorphism which maps
`B₀` to `B₀'` and `u` to `u'`. Then the induced homomorphism `N(B) / T(B₀) → N(B') / T(B₀')`
corresponds to the identity of `Y ⋊ W`. -/
theorem normalizerQuotientTranslationEquiv_normalizerQuotientMap (f : B →ₐ[R] B')
    (f₀ : B₀ →ₐ[R] B₀') (hf : f.comp i = i'.comp f₀) (hfu : Units.map (f : B →* B') u = u')
    (q : π.universalNormalizerPoints B ⧸ integralTorusPoints hπ i) :
    normalizerQuotientTranslationEquiv hπ hi' hord' hZ hu' hW'
        (normalizerQuotientMap hπ f f₀ hf q) =
      normalizerQuotientTranslationEquiv hπ hi hord hZ hu hW q := by
  -- Write `q` as the class of `λ(u) g` for a constant point `g`.
  obtain ⟨⟨ψ, w⟩, rfl⟩ := (normalizerQuotientTranslationEquiv hπ hi hord hZ hu hW).symm.surjective q
  obtain ⟨g, hg⟩ := (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mp w.property
  rw [MulEquiv.apply_symm_apply, normalizerQuotientTranslationEquiv_symm_apply _ _ _ _ _ _ ψ hg,
    normalizerQuotientMap_mk, map_mul, universalNormalizerPointsMap_cocharacterPoint,
    universalNormalizerPointsMap_constantNormalizerPoint, hfu,
    normalizerQuotientTranslationEquiv_mk _ _ _ _ _ _ ψ hg]

end MapValue

end Quotient

end

end BialgHom
