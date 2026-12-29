/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.WeakArithmeticForm
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Weierstrass
import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity.Coprime
import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity.FiniteFlat
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Restriction of multiplicative markings to a divisor of the level

For `d ∣ N`, a homomorphism `α : μ_N ⟶ E[N]` of group schemes restricts to a homomorphism
`μ_d ⟶ E[d]` along the inclusion `μ_d ⟶ μ_N` (`EllipticCurveGeom.muHomRestrict`), and a closed
immersion restricts to a closed immersion. So a `μ_N`-marked Weierstrass curve has an underlying
`μ_d`-marked one (`MuMarkedWeierstrassCurve.restrict`). In terms of points of exact order, this is
the map `(E, P) ↦ (E, (N / d) P)`. Restriction commutes with pullback along a pullback square of
elliptic curves, hence with base change and with changes of variables. So a weak arithmetic modular
form of level `d` gives one of level `N` (`TauCeti.weakArithmeticFormsRestrict`).

For coprime `N` and `M`, a `μ_{NM}`-marking is the same as a pair of a `μ_N`-marking and a
`μ_M`-marking on the same curve. No hypothesis on the invertibility of the levels is needed for any
of this.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.muHomRestrict`: the restriction `μ_d ⟶ E[d]` of a
  homomorphism `μ_N ⟶ E[N]`.
* `TauCeti.MuMarkedWeierstrassCurve.restrict`: the `μ_d`-marked curve underlying a `μ_N`-marked one.
* `TauCeti.weakArithmeticFormsRestrict`: the linear map from weak arithmetic modular forms of level
  `d` to those of level `N`, for `d ∣ N`, given by restriction of markings.

## Main results

* `TauCeti.MuMarkedWeierstrassCurve.restrict_pullback`,
  `TauCeti.MuMarkedWeierstrassCurve.restrict_map` and
  `TauCeti.MuMarkedWeierstrassCurve.restrict_smul`: restriction is natural.
* `TauCeti.MuMarkedWeierstrassCurve.restrict_ofSection` and
  `TauCeti.MuMarkedWeierstrassCurve.restrict_ofPoint`: the restriction of a marking given by a
  point.
* `TauCeti.MuMarkedWeierstrassCurve.exists_restrict_eq` and
  `TauCeti.MuMarkedWeierstrassCurve.eq_of_restrict_eq`: for coprime `N` and `M`, markings of levels
  `N` and `M` on the same curve come from exactly one marking of level `N * M`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.5: factorisation of level
  structures into structures of coprime levels.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry WeierstrassCurve
open scoped MonObj
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme

universe u

namespace TauCeti

namespace AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {d N : ℕ} [NeZero d] [NeZero N]

section Restrict

variable (h : d ∣ N) (α : (mu S N).X ⟶ (E.torsion N).X) [IsMonHom α]

/-- **The restriction of a homomorphism `α : μ_N ⟶ E[N]`** to `μ_d`, for `d ∣ N`: the homomorphism
`μ_d ⟶ E[d]` which agrees with `α` after the inclusions into `μ_N` and `E`. -/
noncomputable def muHomRestrict : (mu S d).X ⟶ (E.torsion d).X :=
  torsionLift ((muInclusion S h).hom.hom ≫ α ≫ E.torsionι N) (by
    rw [comp_mulBy, zpow_natCast]
    exact mu_hom_pow_eq_one _)

/-- The restriction of `α`, followed by `E[d] ⟶ E`, is `μ_d ⟶ μ_N` followed by `α` and
`E[N] ⟶ E`. -/
@[reassoc (attr := simp)]
theorem muHomRestrict_torsionι :
    muHomRestrict h α ≫ E.torsionι d = (muInclusion S h).hom.hom ≫ α ≫ E.torsionι N :=
  torsionLift_torsionι _ _

/-- **Characterisation of the restriction.** A morphism `β : μ_d ⟶ E[d]` is the restriction of `α`
exactly when its composite with `E[d] ⟶ E` is `μ_d ⟶ μ_N` followed by `α` and `E[N] ⟶ E`. -/
theorem eq_muHomRestrict_iff {β : (mu S d).X ⟶ (E.torsion d).X} :
    β = muHomRestrict h α ↔
      β ≫ E.torsionι d = (muInclusion S h).hom.hom ≫ α ≫ E.torsionι N := by
  rw [← muHomRestrict_torsionι, cancel_mono]

/-- The restriction of a homomorphism is a homomorphism. -/
instance isMonHom_muHomRestrict : IsMonHom (muHomRestrict h α) :=
  isMonHom_torsionLift _ _

/-- The restriction of a closed immersion is a closed immersion. -/
instance isClosedImmersion_muHomRestrict_left [IsClosedImmersion α.left] :
    IsClosedImmersion (muHomRestrict h α).left := by
  have : Mono α := Over.mono_of_mono_left α
  have : Mono (muHomRestrict h α ≫ E.torsionι d) := by
    rw [muHomRestrict_torsionι]
    infer_instance
  have := mono_of_mono (muHomRestrict h α) (E.torsionι d)
  exact (muHomRestrict h α).isClosedImmersion_left

/-- Restriction to `μ_N` does not change `α`. -/
@[simp]
theorem muHomRestrict_self : muHomRestrict (dvd_refl N) α = α :=
  ((eq_muHomRestrict_iff _ _).mpr (by simp)).symm

/-- Restricting to `μ_d` and then to `μ_e` is restricting to `μ_e`. -/
@[simp]
theorem muHomRestrict_muHomRestrict {e : ℕ} [NeZero e] (h' : e ∣ d) :
    muHomRestrict h' (muHomRestrict h α) = muHomRestrict (h'.trans h) α :=
  (eq_muHomRestrict_iff _ _).mpr (by
    rw [muHomRestrict_torsionι, muHomRestrict_torsionι, ← muInclusion_comp_muInclusion S h' h,
      Grp.comp_hom_hom, Category.assoc])

/-- **Restriction commutes with base change.** -/
theorem muHomPullback_muHomRestrict {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero) :
    muHomPullback d hg h0 (muHomRestrict h α) = muHomRestrict h (muHomPullback N hg h0 α) := by
  refine ((eq_muHomPullback_iff d hg h0 _ _).mpr ?_).symm
  have h1 := congrArg Over.Hom.left (muHomRestrict_torsionι h (muHomPullback N hg h0 α))
  have h2 := congrArg Over.Hom.left (muHomRestrict_torsionι h α)
  simp only [Over.comp_left] at h1 h2
  rw [reassoc_of% h1, h2, muHomPullback_left_torsionι, muInclusion_def, muInclusion_def,
    diagonalizableMap_left_diagonalizableBaseChangeMap_assoc]

end Restrict

end AlgebraicGeometry.EllipticCurveGeom

namespace MuMarkedWeierstrassCurve

open AlgebraicGeometry.EllipticCurveGeom

variable {A B : Type u} [CommRing A] [CommRing B] {d N M : ℕ} [NeZero d] [NeZero N] [NeZero M]

-- `restrict` is exposed, like `pullback`, so that `restrict_marking` is well typed.
/-- **The `μ_d`-marked curve underlying a `μ_N`-marked curve**, for `d ∣ N`: the same curve with the
restriction of the marking to `μ_d`. -/
@[expose] noncomputable def restrict (h : d ∣ N) (X : MuMarkedWeierstrassCurve A N) :
    MuMarkedWeierstrassCurve A d where
  curve := X.curve
  marking := muHomRestrict h X.marking

section Restrict

variable (h : d ∣ N) (X : MuMarkedWeierstrassCurve A N)

@[simp]
theorem restrict_curve : (X.restrict h).curve = X.curve := (rfl)

/-- The marking of the restriction is the restriction of the marking. -/
theorem restrict_marking : (X.restrict h).marking = muHomRestrict h X.marking := (rfl)

/-- Restriction to the same level does not change a marked curve. -/
@[simp]
theorem restrict_self : X.restrict (dvd_refl N) = X := by
  simp only [restrict, muHomRestrict_self]

/-- Restricting twice is restricting to the smaller level. -/
@[simp]
theorem restrict_restrict {e : ℕ} [NeZero e] (h' : e ∣ d) :
    (X.restrict h).restrict h' = X.restrict (h'.trans h) := by
  simp only [restrict, muHomRestrict_muHomRestrict]

/-- Restriction commutes with pullback along a pullback square of elliptic curves. -/
theorem restrict_pullback {W : WeierstrassCurve B} [W.IsElliptic]
    {g : W.toEllipticCurveGeom.carrier ⟶ X.curve.toEllipticCurveGeom.carrier}
    {f : Spec (.of B) ⟶ Spec (.of A)}
    (hg : IsPullback g W.toEllipticCurveGeom.structureMap X.curve.toEllipticCurveGeom.structureMap
      f) (h0 : W.toEllipticCurveGeom.zero ≫ g = f ≫ X.curve.toEllipticCurveGeom.zero) :
    (X.pullback W hg h0).restrict h = (X.restrict h).pullback W hg h0 := by
  simp only [restrict, pullback, muHomPullback_muHomRestrict]

/-- Restriction commutes with base change. -/
@[simp]
theorem restrict_map (φ : A →+* B) : (X.map φ).restrict h = (X.restrict h).map φ := by
  rw [map_def, map_def]
  exact restrict_pullback ..

/-- Restriction commutes with changes of variables. -/
@[simp]
theorem restrict_smul (C : VariableChange A) : (C • X).restrict h = C • X.restrict h := by
  rw [smul_def, smul_def]
  exact restrict_pullback ..

/-- **The restriction of a marking given by a point.** Let `ζ` and `ξ` be primitive sections of
`μ_N` and `μ_d` such that `ξ` is the power `ζ ^ m` in `μ_N`. If the marking of `W` carries `ζ` to
`P`, then its restriction carries `ξ` to the multiple `P ^ m`. -/
theorem restrict_ofSection {ζ : 𝟙_ (Over (Spec (.of A))) ⟶ (mu (Spec (.of A)) N).X}
    (hζ : IsPrimitiveSection ζ) {ξ : 𝟙_ (Over (Spec (.of A))) ⟶ (mu (Spec (.of A)) d).X}
    (hξ : IsPrimitiveSection ξ) {m : ℕ} (hm : ξ ≫ (muInclusion _ h).hom.hom = ζ ^ m)
    (W : WeierstrassCurve A) [W.IsElliptic]
    (P : 𝟙_ (Over (Spec (.of A))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap)
    (hP : W.toEllipticCurveGeom.IsOfExactOrder P N)
    (hP' : W.toEllipticCurveGeom.IsOfExactOrder (P ^ m) d) :
    (ofSection hζ W P hP).restrict h = ofSection hξ W (P ^ m) hP' := by
  -- the marking ends in `W[N]`, since the curve underlying `ofSection hζ W P hP` unfolds to `W`
  let α : (mu (Spec (.of A)) N).X ⟶ (W.toEllipticCurveGeom.torsion N).X :=
    (ofSection hζ W P hP).marking
  have : IsMonHom α := (ofSection hζ W P hP).isMonHom
  have : IsClosedImmersion α.left := (ofSection hζ W P hP).isClosedImmersion
  refine (mk_eq_ofSection_iff hξ W _ hP' (muHomRestrict h α)).mpr ?_
  rw [muHomRestrict_torsionι, reassoc_of% hm, MonObj.pow_comp]
  exact congrArg (· ^ m) (comp_ofSection_marking hζ W P hP)

end Restrict

/-- **Restriction of markings over a field** is multiplication of the marked point: if the primitive
section `ξ` of `μ_N` is the power `ζ ^ M` of the primitive section `ζ` of `μ_{NM}`, then restriction
to level `N` sends the marked curve of `(E, P)` to that of `(E, M • P)`. -/
theorem restrict_ofPoint {F : Type u} [Field F] [DecidableEq F]
    {ζ : 𝟙_ (Over (Spec (.of F))) ⟶ (mu (Spec (.of F)) (N * M)).X} (hζ : IsPrimitiveSection ζ)
    {ξ : 𝟙_ (Over (Spec (.of F))) ⟶ (mu (Spec (.of F)) N).X} (hξ : IsPrimitiveSection ξ)
    (hξζ : ξ ≫ (muInclusion _ (dvd_mul_right N M)).hom.hom = ζ ^ M)
    (X : PointedWeierstrassCurve.exactOrder F (N * M)) :
    (ofPoint hζ X).restrict (dvd_mul_right N M) =
      ofPoint hξ (PointedWeierstrassCurve.nsmulExactOrder N M X) := by
  obtain ⟨⟨W, P⟩, hX⟩ := X
  have : W.IsElliptic := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hX).1
  have hval := PointedWeierstrassCurve.val_nsmulExactOrder_apply M ⟨⟨W, P⟩, hX⟩
  have hX' : (⟨W, M • P⟩ : PointedWeierstrassCurve F) ∈ PointedWeierstrassCurve.exactOrder F N :=
    hval ▸ (PointedWeierstrassCurve.nsmulExactOrder N M ⟨⟨W, P⟩, hX⟩).property
  have h : W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (M • P)) =
      W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P) ^ M := by rw [ofAdd_nsmul, map_pow]
  have hP := (W.isOfExactOrder_toEllipticCurveGeomPointsMulEquiv_symm_iff
    hξ.isUnit_natCast.ne_zero).mpr ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hX').2
  rw [ofPoint_mk, restrict_ofSection _ hζ hξ hξζ W _ _ (h ▸ hP),
    show PointedWeierstrassCurve.nsmulExactOrder N M ⟨⟨W, P⟩, hX⟩ = ⟨⟨W, M • P⟩, hX'⟩ from
      Subtype.ext hval, ofPoint_mk]
  exact ofSection_congr hξ rfl h.symm

/-! ### Coprime levels -/

/-- **A marking of level `N * M` is determined by its restrictions to levels `N` and `M`**, for
coprime `N` and `M`. -/
theorem eq_of_restrict_eq (h : N.Coprime M) {X Y : MuMarkedWeierstrassCurve A (N * M)}
    (hN : X.restrict (dvd_mul_right N M) = Y.restrict (dvd_mul_right N M))
    (hM : X.restrict (dvd_mul_left M N) = Y.restrict (dvd_mul_left M N)) : X = Y := by
  obtain ⟨W, α⟩ := X
  obtain ⟨W', β⟩ := Y
  obtain rfl : W = W' := by simpa only [restrict_curve] using congrArg curve hN
  simp only [restrict, mk_inj] at hN hM ⊢
  rw [← cancel_mono (W.toEllipticCurveGeom.torsionι _)]
  refine mu_hom_ext_of_coprime h ?_ ?_
  · rw [← muHomRestrict_torsionι, ← muHomRestrict_torsionι, hN]
  · rw [← muHomRestrict_torsionι, ← muHomRestrict_torsionι, hM]

/-- **Markings of coprime levels `N` and `M` on the same curve come from a marking of level
`N * M`**, which is unique by `eq_of_restrict_eq`. -/
theorem exists_restrict_eq (h : N.Coprime M) (X : MuMarkedWeierstrassCurve A N)
    (Y : MuMarkedWeierstrassCurve A M) (hXY : X.curve = Y.curve) :
    ∃ Z : MuMarkedWeierstrassCurve A (N * M),
      Z.restrict (dvd_mul_right N M) = X ∧ Z.restrict (dvd_mul_left M N) = Y := by
  obtain ⟨W, α⟩ := X
  obtain ⟨W', β⟩ := Y
  obtain rfl : W = W' := hXY
  let E := W.toEllipticCurveGeom
  obtain ⟨k, hk, hN, hM⟩ := exists_muInclusion_comp_eq h (α ≫ E.torsionι N) (β ≫ E.torsionι M)
  let δ : (mu (Spec (.of A)) (N * M)).X ⟶ (E.torsion (N * M : ℕ)).X := torsionLift k (by
    rw [comp_mulBy, zpow_natCast, mu_hom_pow_eq_one])
  have hβ : δ ≫ E.torsionι (N * M : ℕ) = k := torsionLift_torsionι _ _
  have : IsMonHom δ := isMonHom_torsionLift _ _
  have hN' : muHomRestrict (dvd_mul_right N M) δ = α := by
    rw [← cancel_mono (E.torsionι N), muHomRestrict_torsionι, hβ, hN]
  have hM' : muHomRestrict (dvd_mul_left M N) δ = β := by
    rw [← cancel_mono (E.torsionι M), muHomRestrict_torsionι, hβ, hM]
  -- `k` is a monomorphism since its restrictions, the given markings, are
  have : Mono α := Over.mono_of_mono_left α
  have : Mono β := Over.mono_of_mono_left β
  have : Mono ((muInclusion (Spec (.of A)) (dvd_mul_right N M)).hom.hom ≫ k) := by
    rw [hN]; infer_instance
  have : Mono ((muInclusion (Spec (.of A)) (dvd_mul_left M N)).hom.hom ≫ k) := by
    rw [hM]; infer_instance
  have : Mono (δ ≫ E.torsionι (N * M : ℕ)) := hβ ▸ mono_of_mono_muInclusion_comp k
  have : Mono δ := mono_of_mono δ (E.torsionι (N * M : ℕ))
  have : IsClosedImmersion δ.left := δ.isClosedImmersion_left
  exact ⟨⟨W, δ⟩, by simp only [restrict, hN'], by simp only [restrict, hM']⟩

end MuMarkedWeierstrassCurve

/-! ### Restriction of forms -/

open MuMarkedWeierstrassCurve TauCeti.WeierstrassCurve

variable {K : Type u} [CommRing K] {d N : ℕ} [NeZero d] [NeZero N] {k : ℤ}

/-- A weak arithmetic modular form `f` of level `d` gives one of every multiple `N` of `d`: its
value at a `μ_N`-marked curve is the value of `f` at the restriction of the marking to `μ_d`. -/
theorem IsWeakArithmeticForm.comp_restrict
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A d → A} (hf : IsWeakArithmeticForm k f)
    (h : d ∣ N) : IsWeakArithmeticForm k fun A (X : MuMarkedWeierstrassCurve A N) ↦
      f A (X.restrict h) where
  hasWeight A := hasWeight_iff.mpr fun C X ↦ by rw [restrict_smul, (hf.hasWeight A).apply_smul]
  apply_map φ X := by rw [restrict_map, hf.apply_map]

variable (K) in
/-- **Restriction of the marking on weak arithmetic modular forms**: for `d ∣ N`, the `K`-linear map
from forms of level `d` to forms of level `N` which precomposes with the restriction of markings
from `μ_N` to `μ_d`. -/
noncomputable def weakArithmeticFormsRestrict (h : d ∣ N) (k : ℤ) :
    weakArithmeticForms K d k →ₗ[K] weakArithmeticForms K N k where
  toFun f := ⟨fun A X ↦ f.val A (X.restrict h),
    mem_weakArithmeticForms.mpr ((mem_weakArithmeticForms.mp f.property).comp_restrict h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rule underlying the restriction of a form `f` sends a marked curve to the value of `f` at
its restriction. -/
@[simp]
theorem coe_weakArithmeticFormsRestrict (h : d ∣ N) (f : weakArithmeticForms K d k) :
    (weakArithmeticFormsRestrict K h k f).val = fun A X ↦ f.val A (X.restrict h) := (rfl)

/-- The value of the restriction of a form `f` at `X` is the value of `f` at the restriction of
`X`. -/
@[simp]
theorem MuMarkedWeierstrassCurve.eval_weakArithmeticFormsRestrict {A : Type u} [CommRing A]
    [Algebra K A] (X : MuMarkedWeierstrassCurve A N) (h : d ∣ N) (f : weakArithmeticForms K d k) :
    X.eval K k (weakArithmeticFormsRestrict K h k f) = (X.restrict h).eval K k f := by
  rw [eval_apply, eval_apply, coe_weakArithmeticFormsRestrict]

/-- Restriction to the same level is the identity. -/
@[simp]
theorem weakArithmeticFormsRestrict_self (k : ℤ) :
    weakArithmeticFormsRestrict K (dvd_refl N) k = LinearMap.id :=
  LinearMap.ext fun f ↦ Subtype.ext <| funext₂ fun A X ↦ by simp

/-- Restriction from level `e` to level `d` and then to level `N` is restriction from level `e` to
level `N`. -/
@[simp]
theorem weakArithmeticFormsRestrict_comp {e : ℕ} [NeZero e] (h : d ∣ N) (h' : e ∣ d) (k : ℤ) :
    weakArithmeticFormsRestrict K h k ∘ₗ weakArithmeticFormsRestrict K h' k =
      weakArithmeticFormsRestrict K (h'.trans h) k :=
  LinearMap.ext fun f ↦ Subtype.ext <| funext₂ fun A X ↦ by simp

end TauCeti
