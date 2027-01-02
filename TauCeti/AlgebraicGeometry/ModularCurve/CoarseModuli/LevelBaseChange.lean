/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.BaseChange
public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.JMap
public import TauCeti.AlgebraicGeometry.ModularCurve.FlatOverJLine
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.NaiveLevel
import Mathlib.Tactic.ComputeDegree
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.FiniteOverJLine
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.KatzMazurQuotient
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.NaiveLevelInertia
import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.StandardLevel
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility

/-!
# Base change of the coarse moduli schemes of `[Γ(N)]/H`

Let `N ≥ 3`, let `H` be a subgroup of `GL₂(ℤ/Nℤ)`, and let `[Γ(N)]/H` be the quotient by `H` of the
moduli problem of naive `[Γ(N)]`-structures over `Ell/B`. This file proves that the formation of its
coarse moduli scheme `M([Γ(N)]/H)` commutes with every base change `B' ⟶ B`
(`TauCeti.AlgebraicGeometry.CoarseModuliData.isPullback_baseChangeMap_gammaNaiveQuotient`). There is
no condition on the order of `H`, which may be divisible by residue characteristics of `B'`. The
integer `N` need not be invertible on `B`; but `[Γ(N)]/H` has no level structures over a nonempty
base on which `N` is nowhere invertible, so the assertion concerns the part of `B` over `ℤ[1/N]`.

Since `B` has a morphism to `Spec ℤ`, and `[Γ(N)]/H` over `Ell/B` is the restriction of `[Γ(N)]/H`
over `Ell/ℤ`, it suffices to treat the base changes `Spec R' ⟶ Spec R` with `R = ℤ`. The scheme
`M([Γ(N)]/H)` over `R` is the quotient of the fine moduli scheme `Y_full(N)` by `H`. As `Y_full(N)`
is smooth over the regular ring `R`, it is flat over this quotient. Invariants under a finite group
need not commute with base change, but by flatness they do so over the locus where the inertia
groups act trivially. This locus contains the complement of the divisor `j(j - 1728) = 0`: an
elliptic curve with `j ≠ 0, 1728` has no automorphisms besides `±1`. The scheme `M([Γ(N)]/H)` is
flat over the `j`-line, so the function `j(j - 1728)`, a monic polynomial in `j`, stays a
nonzerodivisor on the base change to `R'`. It follows that invariants commute with this base change
over all of `M([Γ(N)]/H)`.

If `N` is invertible on `B`, then `[Γ₀(N)]`, and `[Γ₁(N)]/H` for a subgroup `H` of `(ℤ/Nℤ)ˣ`, are
quotients of `[Γ(N)]`. So the formation of their coarse moduli schemes also commutes with base
change, and these schemes are finite and flat over the `j`-line.

## Main results

* `TauCeti.AlgebraicGeometry.CoarseModuliData.flat_toJLine_gammaNaiveQuotient`: over every
  ring, the coarse moduli scheme of `[Γ(N)]/H` is flat over the `j`-line.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isFinite_toJLine_gammaNaiveQuotient`: over every
  ring in which `N` is invertible, the coarse moduli scheme of `[Γ(N)]/H` is finite over the
  `j`-line.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isFinite_and_flat_toJLine_of_isFppfQuotient`: the same
  for every moduli problem that is the quotient of `[Γ(N)]` by `H`.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isFinite_toJLine_gammaZero` and
  `TauCeti.AlgebraicGeometry.CoarseModuliData.flat_toJLine_gammaZero`: the same for the coarse
  moduli scheme `Y₀(N)` of `[Γ₀(N)]`.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isPullback_baseChangeMap_gammaNaiveQuotient`: the
  formation of the coarse moduli scheme of `[Γ(N)]/H` commutes with base change.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isPullback_baseChangeMap_of_isFppfQuotient`: the
  same for every moduli problem that is the quotient of `[Γ(N)]` by a subgroup, for `N` invertible.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §8.1.6 and §8.5.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry Polynomial TauCeti.SchemeInertia

universe u

namespace TauCeti.AlgebraicGeometry.CoarseModuliData

open ModuliProblem

section Regular

variable {R : Type u} [CommRing R] {N : ℕ} [NeZero N] (h3 : 3 ≤ N)
  (H : Subgroup (GL (Fin 2) (ZMod N)))

variable (R) in
/-- The base of `Y_full(N)` over `R`, as a coarse moduli scheme of `[Γ(N)]`. -/
private noncomputable abbrev yFullData : CoarseModuliData (gammaNaive (Spec (.of R)) N) :=
  ofRepresentableBy (gammaNaiveRepresentableBy (Spec (.of R)) h3)

variable (R) in
/-- The action of `H` on the base of `Y_full(N)` over `R`. -/
private noncomputable abbrev yFullAction : H.op →* Aut (yFullData R h3).M :=
  (yFullData R h3).mapAut.comp (gammaNaiveKatzMazurQuotientData H).act

variable (R) in
/-- The scheme `Y_full(N)` is flat over its quotient by `H`. -/
private theorem flat_projection_yFullAction [IsRegularRing R] :
    Flat (InvariantQuotient.projection (yFullAction R h3 H) hasInvariantAffineCover_yFull) :=
  flat_projection_yFull fun g ↦ by
    rw [MonoidHom.comp_apply, mapAut_apply_asIso, mapIso_hom, map_structureMap]

variable {H}

include h3 in
/-- Over a regular ring, the coarse moduli scheme of `[Γ(N)]/H` is flat over the `j`-line. -/
private theorem flat_toJLine_gammaNaiveQuotient_of_isRegularRing [IsRegularRing R]
    (D : CoarseModuliData (gammaNaiveQuotient (Spec (.of R)) H)) : Flat D.toJLine := by
  let C := yFullData R h3
  let K := gammaNaiveKatzMazurQuotientData (B := Spec (.of R)) H
  have h := K.projection_comp_coarseQuotientIso_hom C D hasInvariantAffineCover_yFull
  have : Flat (C.map D K.q) :=
    h ▸ MorphismProperty.comp_mem _ _ _ (flat_projection_yFullAction R h3 H) inferInstance
  have : Surjective (C.map D K.q) := h ▸ inferInstance
  have : Flat (C.map D K.q ≫ D.toJLine) := by
    rw [C.map_toJLine, ofRepresentableBy_toJLine]
    exact EllObj.flat_toJLine_yFull h3
  exact Flat.of_comp_surjective (C.map D K.q) _

/-- If an element of `H` fixes a point of `Y_full(N)` where `j(j - 1728)` does not vanish, then it
acts trivially on `Y_full(N)`. -/
private theorem yFullAction_eq_one_of_mem_inertia {x : (yFullData R h3).M}
    (hx : x ∈ (yFullData R h3).M.basicOpen ((yFullData R h3).toJLine.appTop
      ((Scheme.ΓSpecIso (.of R[X])).inv (X * (X - 1728) : R[X]))))
    {g : H.op} (hg : g ∈ inertia (yFullAction R h3 H) x) : yFullAction R h3 H g = 1 := by
  let V := EllObj.yFull (Spec (.of R)) N h3
  have hj : (V.curve.toJLine V.structureMap).appTop
      ((Scheme.ΓSpecIso (.of R[X])).inv (X * (X - 1728) : R[X])) =
        V.curve.j * (V.curve.j - 1728) := by
    rw [EllipticCurveGeom.toJLine_appTop]
    simp
  rw [ofRepresentableBy_toJLine] at hx
  -- a matrix acts on naive structures through an automorphism of `(ℤ/Nℤ)²`
  let σ := MulOpposite.op
    (zmodProdMulAutEquiv N (Matrix.GeneralLinearGroup.adjugateTranspose g.val.unop))
  have h : yFullAction R h3 H g = (yFullData R h3).mapAut (naiveLevelAction _ _ σ) := by
    rw [← gammaNaiveAction_apply]
    simp
  rw [mem_inertia, h] at hg
  -- the point `x` and the open subset in `hx` are in `(yFullData R h3).M`, which is `V.base` by
  -- `ofRepresentableBy_M`
  exact h.trans (mapAut_naiveLevelAction_eq_one_of_mem_inertia _
    ((congrArg (fun a ↦ x ∈ V.base.basicOpen a) hj).mp hx) ((mem_inertia _).mpr hg))

/-- **The quotient of `Y_full(N)` by `H` over a base change.** Let `O` be the base change to `R'` of
the coarse moduli scheme `M([Γ(N)]/H)` over `R`, and let `q : X' ⟶ O` be the base change of
`Y_full(N) ⟶ M([Γ(N)]/H)`, with an action of `H` which lifts the one on `Y_full(N)`. Then `q` is
the categorical quotient by `H`. -/
private theorem isCategoricalQuotient_of_isPullback_yFull [IsRegularRing R] {R' : Type u}
    [CommRing R'] {φ : R →+* R'} {D : CoarseModuliData (gammaNaiveQuotient (Spec (.of R)) H)}
    {O X' : Scheme.{u}} {i : O ⟶ D.M} {t : O ⟶ Spec (.of R')}
    (hO : IsPullback i t D.structureMap (Spec.map (CommRingCat.ofHom φ)))
    {b : X' ⟶ (yFullData R h3).M} {q : X' ⟶ O}
    (hq : IsPullback b q ((yFullData R h3).map D (gammaNaiveQuotientπ _ H)) i)
    {ρ : H.op →* Aut X'} (hρ : ∀ g, (ρ g).asIso.hom ≫ b = b ≫ (yFullAction R h3 H g).asIso.hom)
    (hρq : ∀ g, (ρ g).asIso.hom ≫ q = q) : CategoryTheory.IsCategoricalQuotient ρ q := by
  refine .of_existsUnique_comp_eq hρq fun Z f hf ↦ ?_
  -- replace `D.M` by the quotient of `Y_full(N)` by `H`
  let C := yFullData R h3
  have hcov := hasInvariantAffineCover_yFull (σ := yFullAction R h3 H)
  let κ := (gammaNaiveKatzMazurQuotientData H).coarseQuotientIso C D hcov
  have hκ : InvariantQuotient.projection _ hcov ≫ κ.hom = C.map D (gammaNaiveQuotientπ _ H) :=
    ((gammaNaiveKatzMazurQuotientData H).projection_comp_coarseQuotientIso_hom C D hcov).trans
      congr(C.map D $(katzMazurQuotientDataOfFree_q _ _))
  have := flat_projection_yFullAction R h3 H
  have := flat_toJLine_gammaNaiveQuotient_of_isRegularRing h3 D
  let c := (Scheme.ΓSpecIso (.of R[X])).inv (X * (X - 1728) : R[X])
  refine InvariantQuotient.existsUnique_comp_eq_of_isPullback_projection_of_forall_mem_inertia hcov
    (s := (κ.hom ≫ D.toJLine).appTop c) (i := i ≫ κ.inv) (fun x hx g hg ↦ ?_) (fun W ↦ ?_)
    (hq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) κ.symm (by simp) (by simp)
      (by simp [C, ← hκ]) (by simp)) hρ hρq f hf
  · refine yFullAction_eq_one_of_mem_inertia h3 ?_ hg
    rwa [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, reassoc_of% hκ, C.map_toJLine] at hx
  · have hP : (X * (X - 1728) : R[X]).Monic := by monicity!
    have hc : (i ≫ κ.inv).appTop ((κ.hom ≫ D.toJLine).appTop c) = (i ≫ D.toJLine).appTop c := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc, κ.inv_hom_id_assoc]
    rw [hc]
    exact D.isSMulRegular_map_appTop_comp_toJLine φ hO hP W

include h3 in
/-- The case of an affine scheme over the spectrum of a regular ring. -/
private theorem isPullback_baseChangeMap_gammaNaiveQuotient_of_isRegularRing [IsRegularRing R]
    {R' : Type u} [CommRing R'] (φ : R →+* R')
    (D : CoarseModuliData (gammaNaiveQuotient (Spec (.of R)) H))
    (D' : CoarseModuliData
      ((gammaNaiveQuotient (Spec (.of R)) H).restrict (Spec.map (CommRingCat.ofHom φ)))) :
    IsPullback (D'.baseChangeMap D (𝟙 _)) D'.structureMap D.structureMap
      (Spec.map (CommRingCat.ofHom φ)) := by
  let p := Spec.map (CommRingCat.ofHom φ)
  let r := gammaNaiveRepresentableBy (Spec (.of R)) h3
  let C := yFullData R h3
  let C' := ofRepresentableBy (restrictRepresentableBy p r)
  let K' : KatzMazurQuotientData _ ((gammaNaiveQuotient (Spec (.of R)) H).restrict p) _ :=
    katzMazurQuotientDataOfFreeRestrict _ _ p
  have hC : IsPullback (C'.baseChangeMap C (𝟙 _)) C'.structureMap C.structureMap p :=
    isPullback_baseChangeMap_of_representableBy r C' C (Iso.refl _)
  have hO := IsPullback.of_hasPullback D.structureMap p
  let q : C'.M ⟶ pullback D.structureMap p := C'.map D' K'.q ≫ D'.toPullback D (𝟙 _)
  have hqt : q ≫ pullback.snd _ _ = C'.structureMap := by
    rw [Category.assoc, D'.toPullback_snd, C'.map_structureMap]
  have hq : IsPullback (C'.baseChangeMap C (𝟙 _)) q (C.map D (gammaNaiveQuotientπ _ H))
      (pullback.fst _ _) :=
    .of_bot (by rwa [hqt, C.map_structureMap]) (by simp [q, K', p]) hO
  have hσ (g) : ((C'.mapAut.comp K'.act) g).asIso.hom ≫ C'.baseChangeMap C (𝟙 _) =
      C'.baseChangeMap C (𝟙 _) ≫ (yFullAction R h3 H g).asIso.hom := by
    simp [K', p, C]
  rw [← D'.isIso_toPullback_iff]
  refine (K'.isCategoricalQuotient_map C' D').isIso_of_comp
    (isCategoricalQuotient_of_isPullback_yFull h3 hO hq hσ fun g ↦ hO.hom_ext ?_ ?_)
  · have h := ((gammaNaiveKatzMazurQuotientData H).isCategoricalQuotient_map C D).asIso_hom_comp g
    rw [katzMazurQuotientDataOfFree_q] at h
    rw [Category.assoc, ← hq.w, reassoc_of% hσ g, h]
  · rw [Category.assoc, hqt, MonoidHom.comp_apply, C'.mapAut_apply_asIso, C'.mapIso_hom,
      C'.map_structureMap]

end Regular

variable {B B' : Scheme.{u}} {p : B' ⟶ B} {N : ℕ} [NeZero N] {H : Subgroup (GL (Fin 2) (ZMod N))}
  {P' : ModuliProblem B'}

/-- The case of a morphism to `Spec ℤ`. By `isPullback_baseChangeMap_of_openCover` it suffices to
treat the affine opens of `B'`. -/
private theorem isPullback_baseChangeMap_gammaNaiveQuotient_int (h3 : 3 ≤ N)
    (p : B' ⟶ Spec (.of (ULift.{u} ℤ))) (C' : CoarseModuliData P')
    (C : CoarseModuliData (gammaNaiveQuotient (Spec (.of (ULift.{u} ℤ))) H))
    (e : P' ≅ (gammaNaiveQuotient (Spec (.of (ULift.{u} ℤ))) H).restrict p) :
    IsPullback (C'.baseChangeMap C e.hom) C'.structureMap C.structureMap p := by
  have : IsRegularRing (ULift.{u} ℤ) := .of_ringEquiv ULift.ringEquiv.symm
  let D := gammaNaiveQuotientRelRepData (B := Spec (.of (ULift.{u} ℤ))) H
  have hD : D.HasProperty @IsAffineHom := hasProperty_isAffineHom_freeQuotientRelRepData _ _
  let q (i) := B'.affineCover.f i ≫ p
  choose C₁ _ using fun i ↦
    ModuliProblem.exists_coarseModuliData (D.restrict (q i)) (hD.restrict (q i))
  refine isPullback_baseChangeMap_of_openCover D hD B'.affineCover C' C e C₁ fun i ↦ ?_
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map (CommRingCat.ofHom φ) = q i :=
    ⟨(Spec.preimage (q i)).hom, Spec.map_preimage (q i)⟩
  have (D' : CoarseModuliData ((gammaNaiveQuotient (Spec (.of (ULift.{u} ℤ))) H).restrict (q i))) :
      IsPullback (D'.baseChangeMap C (𝟙 _)) D'.structureMap C.structureMap (q i) := by
    revert D'
    rw [← hφ]
    exact isPullback_baseChangeMap_gammaNaiveQuotient_of_isRegularRing h3 φ C
  exact this (C₁ i)

/-- **Base change of the coarse moduli scheme of `[Γ(N)]/H`.** Let `N ≥ 3`, let `H` be a subgroup of
`GL₂(ℤ/Nℤ)`, and let `p : B' ⟶ B` be a morphism of schemes. The coarse moduli scheme over `B'` of
the restriction of `[Γ(N)]/H` along `p` is the fibre product of `B'` and the coarse moduli scheme of
`[Γ(N)]/H` over `B`. Nothing is assumed about the order of `H` or about `p`.

The problem `P'` can be `[Γ(N)]/H` over `Ell/B'`, with `e` the inverse of
`ModuliProblem.gammaNaiveQuotientRestrictIso H p`. -/
theorem isPullback_baseChangeMap_gammaNaiveQuotient (h3 : 3 ≤ N) (C' : CoarseModuliData P')
    (C : CoarseModuliData (gammaNaiveQuotient B H)) (e : P' ≅ (gammaNaiveQuotient B H).restrict p) :
    IsPullback (C'.baseChangeMap C e.hom) C'.structureMap C.structureMap p := by
  let Z : Scheme.{u} := Spec (.of (ULift.{u} ℤ))
  let t : B ⟶ Z := specULiftZIsTerminal.from B
  let D := gammaNaiveQuotientRelRepData (B := Z) H
  obtain ⟨C₀, _⟩ := ModuliProblem.exists_coarseModuliData D
    (hasProperty_isAffineHom_freeQuotientRelRepData _ _)
  let e₁ := (gammaNaiveQuotientRestrictIso H t).symm
  let e₂ : P' ≅ (gammaNaiveQuotient Z H).restrict (p ≫ t) :=
    e ≪≫ Functor.isoWhiskerLeft (EllObj.map p).op e₁ ≪≫ restrictCompIso _ rfl
  have h₁ := isPullback_baseChangeMap_gammaNaiveQuotient_int h3 t C C₀ e₁
  have h₂ := isPullback_baseChangeMap_gammaNaiveQuotient_int h3 (p ≫ t) C' C₀ e₂
  refine .of_right ?_ (C'.baseChangeMap_structureMap C e.hom) h₁
  rwa [C.baseChangeMap_comp_baseChangeMap C₀ e₁.hom rfl C' e.hom]

omit [NeZero N] in
/-- **Base change of the coarse moduli scheme of a quotient of `[Γ(N)]`.** Let `N ≥ 3` be invertible
on `B`, let `𝒬` be the fppf quotient of `[Γ(N)]` by a subgroup of `GL₂(ℤ/Nℤ)`, for instance
`[Γ₁(N)]/H` (`ModuliProblem.isFppfQuotient_comp_gammaOneQuotientπ`), and let `p : B' ⟶ B` be a
morphism of schemes. The coarse moduli scheme over `B'` of the restriction of `𝒬` along `p` is the
fibre product of `B'` and the coarse moduli scheme of `𝒬` over `B`. -/
theorem isPullback_baseChangeMap_of_isFppfQuotient {Q : ModuliProblem B} {ψ : gammaNaive B N ⟶ Q}
    (hψ : IsFppfQuotient ((gammaNaiveAction B N).comp H.op.subtype) ψ)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h3 : 3 ≤ N) (C' : CoarseModuliData P')
    (C : CoarseModuliData Q) (e : P' ≅ Q.restrict p) :
    IsPullback (C'.baseChangeMap C e.hom) C'.structureMap C.structureMap p := by
  have : NeZero N := ⟨by lia⟩
  let e₁ : gammaNaiveQuotient B H ≅ Q := hψ.gammaNaiveQuotientIso hN
  obtain ⟨D, _⟩ := exists_coarseModuliData (gammaNaiveQuotientRelRepData (B := B) H)
    (hasProperty_isAffineHom_freeQuotientRelRepData _ _)
  have h := isPullback_baseChangeMap_gammaNaiveQuotient h3 C' D
    (e ≪≫ Functor.isoWhiskerLeft (EllObj.map p).op e₁.symm)
  refine h.of_iso (Iso.refl _) (D.mapIso C e₁) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [← Functor.whiskerLeft_comp]
  · simp
  · simp
  · simp

section JLine

variable {R : Type u} [CommRing R]

/-- The formation of the `j`-map of the coarse moduli scheme of `[Γ(N)]/H` commutes with every
change of the base ring. -/
private theorem isPullback_toJLine_gammaNaiveQuotient {R₀ : Type u} [CommRing R₀] (φ : R₀ →+* R)
    (h3 : 3 ≤ N) (C : CoarseModuliData (gammaNaiveQuotient (Spec (.of R)) H))
    (C₀ : CoarseModuliData (gammaNaiveQuotient (Spec (.of R₀)) H)) :
    IsPullback (C.baseChangeMap C₀
        (gammaNaiveQuotientRestrictIso H (Spec.map (CommRingCat.ofHom φ))).symm.hom)
      C.toJLine C₀.toJLine (Spec.map (CommRingCat.ofHom (mapRingHom φ))) :=
  C₀.isPullback_toJLine φ C _ (isPullback_baseChangeMap_gammaNaiveQuotient h3 C C₀ _)
    (C.classify_baseChangeMap C₀ _)

/-- **The coarse moduli scheme of `[Γ(N)]/H` is flat over the `j`-line**, for `N ≥ 3` and a
subgroup `H` of `GL₂(ℤ/Nℤ)`, over every ring `R`. -/
theorem flat_toJLine_gammaNaiveQuotient (h3 : 3 ≤ N)
    (C : CoarseModuliData (gammaNaiveQuotient (Spec (.of R)) H)) : Flat C.toJLine := by
  let φ : ULift.{u} ℤ →+* R := (Int.castRingHom R).comp ULift.ringEquiv.toRingHom
  have : IsRegularRing (ULift.{u} ℤ) := .of_ringEquiv ULift.ringEquiv.symm
  obtain ⟨C₀, _⟩ := ModuliProblem.exists_coarseModuliData
    (gammaNaiveQuotientRelRepData (B := Spec (.of (ULift.{u} ℤ))) H)
    (hasProperty_isAffineHom_freeQuotientRelRepData _ _)
  exact MorphismProperty.of_isPullback (isPullback_toJLine_gammaNaiveQuotient φ h3 C C₀)
    (flat_toJLine_gammaNaiveQuotient_of_isRegularRing h3 C₀)

/-- **The coarse moduli scheme of `[Γ(N)]/H` is finite over the `j`-line**, for `N ≥ 3` and a
subgroup `H` of `GL₂(ℤ/Nℤ)`, over every ring `R` in which `N` is invertible. The ring need not be
Noetherian, since the `j`-map is the base change of that over a Noetherian ring. -/
theorem isFinite_toJLine_gammaNaiveQuotient
    (hN : ∀ b : Spec (.of R), (N : (Spec (.of R)).residueField b) ≠ 0) (h3 : 3 ≤ N)
    (C : CoarseModuliData (gammaNaiveQuotient (Spec (.of R)) H)) : IsFinite C.toJLine := by
  obtain ⟨R₀, _, _, _, _, hN₀, ⟨φ⟩⟩ :=
    Scheme.exists_ringHom_of_forall_natCast_residueField_ne_zero hN
  obtain ⟨C₀, _⟩ := ModuliProblem.exists_coarseModuliData
    (gammaNaiveQuotientRelRepData (B := Spec (.of R₀)) H)
    (hasProperty_isAffineHom_freeQuotientRelRepData _ _)
  exact MorphismProperty.of_isPullback (isPullback_toJLine_gammaNaiveQuotient φ h3 C C₀)
    (C₀.isFinite_toJLine _ (hasProperty_isFinite_gammaNaiveQuotientRelRepData H hN₀))

omit [NeZero N] in
/-- **The coarse moduli scheme of a quotient of `[Γ(N)]` is finite and flat over the `j`-line**, for
`N ≥ 3` invertible in the ring `R` and every moduli problem `𝒬` that is the fppf quotient of
`[Γ(N)]` by a subgroup of `GL₂(ℤ/Nℤ)`. -/
theorem isFinite_and_flat_toJLine_of_isFppfQuotient {Q : ModuliProblem (Spec (.of R))}
    {ψ : gammaNaive (Spec (.of R)) N ⟶ Q}
    (h : IsFppfQuotient ((gammaNaiveAction (Spec (.of R)) N).comp H.op.subtype) ψ)
    (hN : ∀ b : Spec (.of R), (N : (Spec (.of R)).residueField b) ≠ 0) (h3 : 3 ≤ N)
    (C : CoarseModuliData Q) : IsFinite C.toJLine ∧ Flat C.toJLine := by
  have : NeZero N := ⟨by lia⟩
  obtain ⟨D, _⟩ := exists_coarseModuliData (gammaNaiveQuotientRelRepData (B := Spec (.of R)) H)
    (hasProperty_isAffineHom_freeQuotientRelRepData _ _)
  let e := h.gammaNaiveQuotientIso hN
  exact ⟨(D.morphismProperty_toJLine_iff C e @IsFinite).mp
      (isFinite_toJLine_gammaNaiveQuotient hN h3 D),
    (D.morphismProperty_toJLine_iff C e @Flat).mp (flat_toJLine_gammaNaiveQuotient h3 D)⟩

omit [NeZero N] in
/-- **The `j`-map of `Y₀(N)`**, the coarse moduli scheme of `[Γ₀(N)]`, **is finite**, over every
ring in which `N ≥ 3` is invertible. -/
theorem isFinite_toJLine_gammaZero
    (hN : ∀ b : Spec (.of R), (N : (Spec (.of R)).residueField b) ≠ 0) (h3 : 3 ≤ N)
    (C : CoarseModuliData (gammaZero (Spec (.of R)) N)) : IsFinite C.toJLine :=
  have : NeZero N := ⟨by lia⟩
  (isFinite_and_flat_toJLine_of_isFppfQuotient (isFppfQuotient_comp_gammaOneToGammaZero hN) hN
    h3 C).1

omit [NeZero N] in
/-- **The `j`-map of `Y₀(N)`**, the coarse moduli scheme of `[Γ₀(N)]`, **is flat**, over every ring
in which `N ≥ 3` is invertible. -/
theorem flat_toJLine_gammaZero
    (hN : ∀ b : Spec (.of R), (N : (Spec (.of R)).residueField b) ≠ 0) (h3 : 3 ≤ N)
    (C : CoarseModuliData (gammaZero (Spec (.of R)) N)) : Flat C.toJLine :=
  have : NeZero N := ⟨by lia⟩
  (isFinite_and_flat_toJLine_of_isFppfQuotient (isFppfQuotient_comp_gammaOneToGammaZero hN) hN
    h3 C).2

end JLine

end TauCeti.AlgebraicGeometry.CoarseModuliData
