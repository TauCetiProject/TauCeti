/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.InverseLimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist.Quotient

-- These concrete limit constructions compare the underlying carriers and topologies.
import all TauCeti.FieldTheory.GaloisCohomology.Kummer.InverseLimit
import all TauCeti.Algebra.Module.Torsion.TateModule
import all TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
import all TauCeti.FieldTheory.GaloisCohomology.Coefficients
import all TauCeti.RepresentationTheory.Continuous.TopRep.RestrictScalars

/-!
# Compact Tate coefficients and the Kummer coefficient limit

The compact Tate representation uses `PadicTateTwist` with its inverse-limit topology and
cyclotomic Galois action. Its roots-of-unity projections identify its underlying additive
representation with the limit of `kummerCoeffTower`. In particular continuous cohomology
of the actual Tate twist can be compared with the finite Kummer coefficient groups.

## References

* K. Rubin, *Euler Systems*, Appendix B, §2, Proposition 2.3.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopRep

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]

/-- The compact Tate twist `ℤ_p(1)` of the separable closure, with its cyclotomic action. -/
abbrev compactTateCoefficients : TopRep ℤ_[p] (AbsoluteGaloisGroup K) :=
  -- Pin the carrier so the constructor uses the Tate module's topology and scalar action.
  TopRep.of (show ContRepresentation ℤ_[p] (AbsoluteGaloisGroup K)
    (PadicTateTwist p (SeparableClosure K)) from {
    toMonoidHom := {
      toFun g := ((cyclotomicCharacter (SeparableClosure K) p g.toRingEquiv : ℤ_[p]ˣ) :
        ℤ_[p]) • ContinuousLinearMap.id ℤ_[p] (PadicTateTwist p (SeparableClosure K))
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        -- Evaluation removes the continuous-linear-map wrapper; the character sends one to one.
        change (((cyclotomicCharacter (SeparableClosure K) p) 1 : ℤ_[p]ˣ) : ℤ_[p]) • x = x
        simp only [map_one, Units.val_one, one_smul]
      map_mul' g h := by
        apply ContinuousLinearMap.ext
        intro x
        -- The ring-equivalence map preserves multiplication definitionally.
        change (((cyclotomicCharacter (SeparableClosure K) p)
          (g.toRingEquiv * h.toRingEquiv) : ℤ_[p]ˣ) : ℤ_[p]) • x =
          ((cyclotomicCharacter (SeparableClosure K) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) •
          (((cyclotomicCharacter (SeparableClosure K) p h.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) • x)
        simp only [map_mul, Units.val_mul, mul_smul] } })

/-- The action of the compact coefficient object is the existing Tate-module action. -/
@[simp]
theorem compactTateCoefficients_ρ_apply (g : AbsoluteGaloisGroup K)
    (x : PadicTateTwist p (SeparableClosure K)) :
    (compactTateCoefficients p K).ρ g x = PadicTateTwist.galoisRepresentation g x :=
  (PadicTateTwist.galoisRepresentation_apply_eq_smul g x).symm

/-- Projection from the underlying additive Tate representation to its discrete `μ_{p^m}`. -/
def compactTateCoeffProj (m : ℕ) :
    restrictScalarsInt.obj (compactTateCoefficients p K) ⟶
      ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m)) :=
  TopRep.ofHom {
    toContinuousLinearMap := {
      toLinearMap := (PadicTateTwist.proj m).toIntLinearMap
      cont := by
        have hc := ((TateModule.isLocallyConstant_proj (p := p)
          (A := Additive (SeparableClosure K)ˣ) m).comp
            (PadicTateTwist.levelAddEquivRootsOfUnity m)).continuous
        -- Unfold the additive-to-integer-linear and continuous-map wrappers of the constructor.
        change Continuous (fun x : PadicTateTwist p (SeparableClosure K) ↦
          PadicTateTwist.proj m x)
        simpa only [Function.comp_def, ← PadicTateTwist.proj_def] using hc }
    isIntertwining' g := by
      apply ContinuousLinearMap.ext
      intro x
      -- Evaluate the restricted action and use the named Tate-action comparison.
      change PadicTateTwist.proj m
        ((restrictScalarsInt.obj (compactTateCoefficients p K)).ρ g x) = _
      rw [restrictScalarsInt_obj_ρ_apply, compactTateCoefficients_ρ_apply]
      exact PadicTateTwist.proj_galoisRepresentation g x m }

/-- The additive coefficient projection is the roots-of-unity component. -/
@[simp]
theorem compactTateCoeffProj_apply (m : ℕ) (x : PadicTateTwist p (SeparableClosure K)) :
    (compactTateCoeffProj p K m).hom x = PadicTateTwist.proj m x := (rfl)

/-- On the `m`-th coefficient projection, a p-adic scalar acts through its residue modulo
`p^m`. The right-hand scalar is an integer scalar on the discrete coefficient object. -/
theorem smul_comp_compactTateCoeffProj (m : ℕ) (a : ℤ_[p]) :
    restrictScalarsInt.map (a • 𝟙 (compactTateCoefficients p K)) ≫ compactTateCoeffProj p K m =
      compactTateCoeffProj p K m ≫ ((a.appr m : ℤ) • 𝟙 _) := by
  apply TopRep.hom_ext
  apply DFunLike.ext
  intro x
  let t : PadicTateTwist p (SeparableClosure K) := x
  -- Evaluate the coefficient maps before switching from the bundled object to the Tate carrier.
  have ht : PadicTateTwist.proj m (a • t) = (a.appr m : ℤ) • PadicTateTwist.proj m t := by
    rw [natCast_zsmul, PadicTateTwist.proj_def, PadicTateTwist.proj_def,
      TateModule.proj_smul]
    apply Additive.toMul.injective
    apply Subtype.ext
    have h := TateModule.coe_zmod_smul (PadicInt.toZModPow m a) (TateModule.proj m t)
    -- The finite-level equivalence packages the same torsion unit as a root of unity.
    change (↑((PadicInt.toZModPow m a) • TateModule.proj m t) :
      Additive (SeparableClosure K)ˣ).toMul =
      ((PadicTateTwist.proj m t).toMul.val) ^ a.appr m
    rw [h, toMul_nsmul, PadicInt.val_toZModPow_eq_appr, PadicTateTwist.coe_proj]
  change PadicTateTwist.proj m (a • t) = (a.appr m : ℤ) • PadicTateTwist.proj m t
  exact ht

/-- Consecutive coefficient projections commute with the power transition. -/
@[reassoc (attr := simp)]
theorem compactTateCoeffProj_comp_transition (m : ℕ) :
    compactTateCoeffProj p K (m + 1) ≫ kummerCoeffTransition p K m =
      compactTateCoeffProj p K m := by
  apply TopRep.hom_ext
  apply DFunLike.ext
  intro x
  -- The categorical composite evaluates through ConcreteCategory.hom, whereas the apply
  -- lemmas use TopRep.Hom.hom; expose the common coefficient carrier and both wrappers.
  change kummerCoeffPow K (pow_dvd_pow p m.le_succ) (PadicTateTwist.proj (m + 1) x) =
    PadicTateTwist.proj m x
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [coe_toMul_kummerCoeffPow]
  -- The exponent in the roots-of-unity transition is p.
  simp only [Nat.pow_div m.le_succ (Fact.out : p.Prime).pos,
    Nat.succ_sub m.le_refl, Nat.sub_self, pow_one]
  exact PadicTateTwist.coe_tateModuleProj_succ_pow x m

/-- The compact Tate twist, with its finite-level coefficient projections, is a cone. -/
private def compactTateCoeffCone : Cone (kummerCoeffTower p K) where
  pt := restrictScalarsInt.obj (compactTateCoefficients p K)
  π := NatTrans.ofOpSequence (compactTateCoeffProj p K) fun m ↦ by
    rw [Functor.const_obj_map, Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.id_comp _).trans (compactTateCoeffProj_comp_transition p K m).symm

private def compactTateCoeffConeLift (s : Cone (kummerCoeffTower p K)) :
    s.pt →+ PadicTateTwist p (SeparableClosure K) :=
  TateModule.lift
    (fun m ↦ (PadicTateTwist.levelAddEquivRootsOfUnity m).symm.toAddMonoidHom.comp
      (s.π.app (op m)).hom.toAddMonoidHom) fun m ↦ by
        apply AddMonoidHom.ext
        intro x
        apply Subtype.ext
        apply Additive.toMul.injective
        have h := congrArg (fun f ↦ f.hom x) (s.w (homOfLE (Nat.le_succ m)).op)
        rw [Functor.ofOpSequence_map_homOfLE_succ] at h
        -- The ofOpSequence leg has a bundled TopRep carrier, so rewriting with the power-map
        -- apply lemma cannot identify its domain; expose that carrier and the composite map.
        change kummerCoeffPow K (pow_dvd_pow p m.le_succ)
          ((s.π.app (op (m + 1))).hom x) = (s.π.app (op m)).hom x at h
        -- Give both cone coordinates their concrete coefficient types: the coercion lemma
        -- cannot match Additive.toMul through the bundled ofOpSequence carrier otherwise.
        let z : KummerCoeff K (p ^ (m + 1)) := (s.π.app (op (m + 1))).hom x
        let w : KummerCoeff K (p ^ m) := (s.π.app (op m)).hom x
        have hz : kummerCoeffPow K (pow_dvd_pow p m.le_succ) z = w := h
        -- The level equivalences forget only torsion-membership proofs.
        change z.toMul.val ^ p = w.toMul.val
        rw [← hz, coe_toMul_kummerCoeffPow]
        simp only [Nat.pow_div m.le_succ (Fact.out : p.Prime).pos,
          Nat.succ_sub m.le_refl, Nat.sub_self, pow_one]

private theorem proj_compactTateCoeffConeLift (s : Cone (kummerCoeffTower p K))
    (m : ℕ) (x : s.pt) :
    PadicTateTwist.proj m (compactTateCoeffConeLift p K s x) = (s.π.app (op m)).hom x := by
  rw [PadicTateTwist.proj_def, compactTateCoeffConeLift,
    ← AddMonoidHom.comp_apply, TateModule.proj_lift]
  exact (PadicTateTwist.levelAddEquivRootsOfUnity m).apply_symm_apply _

private def compactTateCoeffConeLiftHom (s : Cone (kummerCoeffTower p K)) :
    s.pt ⟶ (compactTateCoeffCone p K).pt := by
  letI : Module ℤ s.pt := s.pt.hV2
  let f : s.pt →L[ℤ] PadicTateTwist p (SeparableClosure K) := {
    toLinearMap := {
      toFun := compactTateCoeffConeLift p K s
      map_add' := map_add _
      map_smul' := fun z x ↦ by
        simpa using map_intCast_smul (compactTateCoeffConeLift p K s) ℤ ℤ z x }
    cont := TateModule.continuous_iff.mpr fun m ↦ by
      have hc : Continuous fun x : s.pt ↦ (s.π.app (op m)).hom x := by
        let q : s.pt ⟶ ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
            (KummerCoeff K (p ^ m)) := s.π.app (op m)
        exact q.hom.continuous
      have he : (fun x ↦ TateModule.proj m (compactTateCoeffConeLift p K s x)) =
          fun x ↦ (PadicTateTwist.levelAddEquivRootsOfUnity m).symm
            ((s.π.app (op m)).hom x) := by
        funext x
        apply (PadicTateTwist.levelAddEquivRootsOfUnity m).injective
        rw [← PadicTateTwist.proj_def]
        exact (proj_compactTateCoeffConeLift p K s m x).trans
          ((PadicTateTwist.levelAddEquivRootsOfUnity m).apply_symm_apply _).symm
      rw [he]
      exact ((IsLocallyConstant.iff_continuous _).mpr hc).comp _ }
  -- Pin both representations to retain the source's supplied integer module structure.
  exact TopRep.ofHom (show ContIntertwiningMap s.pt.ρ
    (restrictScalarsInt.obj (compactTateCoefficients p K)).ρ from {
    toContinuousLinearMap := f
    isIntertwining' g := by
      apply ContinuousLinearMap.ext
      intro x
      apply PadicTateTwist.ext
      intro m
      -- The target representation is the restricted cyclotomic action on the Tate module.
      change PadicTateTwist.proj m (compactTateCoeffConeLift p K s (s.pt.ρ g x)) =
        PadicTateTwist.proj m ((compactTateCoefficients p K).ρ g (compactTateCoeffConeLift p K s x))
      rw [compactTateCoefficients_ρ_apply, proj_compactTateCoeffConeLift,
        PadicTateTwist.proj_galoisRepresentation,
        proj_compactTateCoeffConeLift]
      let q : s.pt ⟶ ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
          (KummerCoeff K (p ^ m)) := s.π.app (op m)
      exact q.hom.isIntertwining g x })

/-- The compact Tate representation is the inverse limit of its discrete Kummer coefficients. -/
private def compactTateCoeffConeIsLimit : IsLimit (compactTateCoeffCone p K) where
  lift := compactTateCoeffConeLiftHom p K
  fac s m := by
    apply TopRep.hom_ext
    apply DFunLike.ext
    intro x
    -- Evaluate the cone leg and the constructed lift on their common Tate-module carrier.
    change PadicTateTwist.proj m.unop (compactTateCoeffConeLift p K s x) = _
    exact proj_compactTateCoeffConeLift p K s m.unop x
  uniq s f hf := by
    apply TopRep.hom_ext
    apply DFunLike.ext
    intro x
    apply PadicTateTwist.ext
    intro m
    have hproj : PadicTateTwist.proj m ((compactTateCoeffConeLiftHom p K s).hom x) =
        (s.π.app (op m)).hom x := proj_compactTateCoeffConeLift p K s m x
    rw [hproj]
    exact congrArg (fun q ↦ q.hom x) (hf (op m))

/-- The canonical coefficient isomorphism from the Tate twist to the Kummer coefficient limit. -/
def compactTateCoeffLimitIso :
    restrictScalarsInt.obj (compactTateCoefficients p K) ≅ limit (kummerCoeffTower p K) :=
  (limit.isoLimitCone ⟨compactTateCoeffCone p K, compactTateCoeffConeIsLimit p K⟩).symm

/-- The coefficient-limit isomorphism preserves every roots-of-unity projection. -/
@[reassoc (attr := simp)]
theorem compactTateCoeffLimitIso_hom_π (m : ℕ) :
    (compactTateCoeffLimitIso p K).hom ≫ limit.π (kummerCoeffTower p K) (op m) =
      compactTateCoeffProj p K m :=
  limit.isoLimitCone_inv_π ⟨compactTateCoeffCone p K, compactTateCoeffConeIsLimit p K⟩ (op m)

end TauCeti
