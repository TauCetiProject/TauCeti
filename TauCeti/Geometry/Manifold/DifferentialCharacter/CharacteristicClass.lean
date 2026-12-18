/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialCharacter.ExactSequence
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.Algebra.Homology.PrincipalIdealRing
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.Topology.Circle.AddCircle

/-!
# The characteristic class of a differential character

Let `M` be a boundaryless smooth manifold. Cheeger and Simons' second exact sequence for the
differential characters of degree `k` (integral differential cohomology of degree `k + 1`) is

`0 → Ωᵏ(M) / Ωᵏ_ℤ(M) → Hᵏ_diff(M) → H^{k+1}(M; ℤ) → 0`,

where `Hᵏ_diff(M)` is the group `TauCeti.differentialCharacters I M k`, the first map sends a smooth
`k`-form `η` to the character `z ↦ ∫_z η mod ℤ` (`TauCeti.differentialCharacters.ofForm`),
`Ωᵏ_ℤ(M)` is the group of forms with integral periods (`TauCeti.integralPeriodForms`), and the
second map is the characteristic class. This file constructs the characteristic class and proves
that the sequence is exact.

* **Real lifts.** The smooth singular integral chains are free abelian groups and their cycles
  split off, so every character `χ` lifts to a real cochain `T` on chains: `χ z = T z mod ℤ` for
  every cycle `z` (`TauCeti.differentialCharacters.IsRealLift`,
  `TauCeti.differentialCharacters.exists_cochain_lift`).
* **The characteristic class.** For a real lift `T`, the real cochain `c ↦ ∫_c curv χ - T (∂c)`
  on `(k + 1)`-chains has integer values, as `χ (∂c) = ∫_c curv χ mod ℤ`, and it is a cocycle, as
  the curvature is closed (`TauCeti.differentialCharacters.IsLiftCocycle`,
  `TauCeti.differentialCharacters.exists_isLiftCocycle`). Two lifts differ on
  cycles by an integral cochain, which extends to all chains since the cycles split off, so the
  class of this cocycle in the integral smooth singular cohomology `H^{k+1}_∞(M; ℤ)` does not
  depend on the lift. This is
  `TauCeti.differentialCharacters.characteristicClass`, characterized through any real lift by
  `TauCeti.differentialCharacters.characteristicClass_eq_homologyπ`. By construction the cocycle
  differs from the integration cochain of the curvature by the real coboundary of `T`. The
  characteristic class is natural under pullback
  (`TauCeti.differentialCharacters.characteristicClass_pullback`).
* **Exactness at the forms.** The character of a form vanishes exactly when the form has
  integral periods (`TauCeti.differentialCharacters.ker_ofForm`).
* **Exactness at the characters.** The character of a form has characteristic class zero, since
  `∫ η` is a real lift and the cocycle `c ↦ ∫_c dη - ∫_{∂c} η` vanishes by Stokes' theorem
  (`TauCeti.differentialCharacters.characteristicClass_ofForm`). Conversely, if the class of `χ`
  vanishes, correcting the lift `T` by an integral cochain makes its coboundary the integration
  cochain of the curvature. By the de Rham theorem the curvature is then exact, `curv χ = dη`
  (`TauCeti.mem_exactForms_of_integrationCochain_eq_d_comp`), so `T - ∫ η` vanishes on boundaries
  and agrees on cycles with the integration cochain of a closed form `ψ`
  (`TauCeti.exists_closedForm_integrationCochain_iCycles_eq`). Hence `χ` is the character of
  `η + ψ` (`TauCeti.differentialCharacters.exact_ofForm_characteristicClass`).
* **Surjectivity.** Given an integral cocycle `u`, the de Rham theorem gives a closed form `φ`
  with periods `u` on cycles. The real cochain `∫ φ - u` vanishes on cycles, so it is the
  coboundary of a real cochain `T`, as `ℝ` is an injective abelian group, and `z ↦ T z mod ℤ` is a
  character of curvature `φ` and characteristic class `[u]`
  (`TauCeti.differentialCharacters.characteristicClass_surjective`).
* **Singular cohomology.** Through the smoothing isomorphism `TauCeti.smoothSingularCohomologyIso`
  the characteristic class takes values in the integral singular cohomology `H^{k+1}(M; ℤ)`
  (`TauCeti.differentialCharacters.singularCharacteristicClass`), with the same naturality,
  exactness and surjectivity
  (`TauCeti.differentialCharacters.singularCharacteristicClass_pullback`,
  `TauCeti.differentialCharacters.exact_ofForm_singularCharacteristicClass`,
  `TauCeti.differentialCharacters.singularCharacteristicClass_surjective`).

Exactness at the characters and surjectivity use the de Rham theorem, so they assume `M`
finite-dimensional, Hausdorff and `σ`-compact.

## References

* J. Cheeger and J. Simons, *Differential characters and geometric invariants*, Geometry and
  Topology (College Park, 1983/84), Lecture Notes in Math. 1167, Springer, 1985, §1, Theorem 1.1.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped Manifold ContDiff

namespace TauCeti

namespace differentialCharacters

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

/-- The complex of smooth singular integral chains of `M`. -/
local notation "𝓒" => SSet.chainComplex (smoothSingularSubcomplex I M : SSet) (ModuleCat.of ℤ ℤ)

/-- The complex of integral cochains on the smooth singular chains of `M`. -/
local notation "𝓛" => _root_.ChainComplex.linearYonedaObj
  (SSet.chainComplex (smoothSingularSubcomplex I M : SSet) (ModuleCat.of ℤ ℤ)) ℤ (ModuleCat.of ℤ ℤ)

/-! The module of cochains `(𝓛).X n` is the module `Hom((𝓒).X n, ℤ)`, whose operations are
those of morphisms. The following evaluation lemmas read them on chains. -/

private theorem cochain_hom_add_apply {n : ℕ} (a b : (𝓛).X n) (c : (𝓒).X n) :
    (a + b).hom c = a.hom c + b.hom c :=
  rfl

private theorem cochain_hom_sub_apply {n : ℕ} (a b : (𝓛).X n) (c : (𝓒).X n) :
    (a - b).hom c = a.hom c - b.hom c :=
  rfl

private theorem cochain_hom_zero_apply {n : ℕ} (c : (𝓒).X n) : (0 : (𝓛).X n).hom c = 0 :=
  rfl

private theorem cochain_ext {n : ℕ} {a b : (𝓛).X n} (h : ∀ c : (𝓒).X n, a.hom c = b.hom c) :
    a = b :=
  ModuleCat.hom_ext (LinearMap.ext h)

section Lift

variable [IsManifold I 1 M]

/-- A real cochain `T` on the smooth singular integral `k`-chains is a **real lift** of a
differential character `χ` if its values on cycles reduce modulo `ℤ` to those of `χ`. -/
def IsRealLift (χ : differentialCharacters I M k) (T : (𝓒).X k ⟶ ModuleCat.of ℤ ℝ) : Prop :=
  ∀ z, ((T.hom ((𝓒).iCycles k z) : ℝ) : UnitAddCircle) = (χ : (𝓒).cycles k →+ UnitAddCircle) z

/-- **Real lifts of differential characters.** Every differential character `χ` lifts to a real
cochain: there is a homomorphism `T` from the smooth singular integral `k`-chains to `ℝ` whose
values on cycles reduce modulo `ℤ` to those of `χ`. -/
theorem exists_cochain_lift (χ : differentialCharacters I M k) :
    ∃ T : (𝓒).X k ⟶ ModuleCat.of ℤ ℝ, IsRealLift χ T := by
  -- The cycles split off the free chains, and the chains are projective, so `χ` composed with a
  -- retraction onto the cycles lifts along `ℝ → ℝ/ℤ`.
  let g₀ : (𝓒).X k →+ UnitAddCircle :=
    (χ : (𝓒).cycles k →+ UnitAddCircle).comp (retraction ((𝓒).iCycles k)).hom.toAddMonoidHom
  let g : (𝓒).X k →ₗ[ℤ] UnitAddCircle :=
    { toFun := g₀
      map_add' := map_add g₀
      map_smul' n c := by simpa using map_intCast_smul g₀ ℤ ℤ n c }
  obtain ⟨T, hT⟩ := Module.projective_lifting_property
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).toIntLinearMap g
    (QuotientAddGroup.mk'_surjective _)
  refine ⟨ModuleCat.ofHom T, fun z ↦ ?_⟩
  have h := LinearMap.congr_fun hT ((𝓒).iCycles k z)
  have hr : (retraction ((𝓒).iCycles k)).hom ((𝓒).iCycles k z) = z :=
    ConcreteCategory.congr_hom (IsSplitMono.id ((𝓒).iCycles k)) z
  simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap] at h
  simpa [g, g₀, hr] using h

end Lift

section Cocycle

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- An integral cochain `x` on the smooth singular `(k + 1)`-chains is the **cocycle of a real
lift** `T` of a differential character `χ` if `x c = ∫_c curv χ - T (∂c)` for every chain `c`. -/
def IsLiftCocycle (χ : differentialCharacters I M k) (T : (𝓒).X k ⟶ ModuleCat.of ℤ ℝ)
    (x : (𝓛).cycles (k + 1)) : Prop :=
  ∀ c, ((((𝓛).iCycles (k + 1) x).hom c : ℤ) : ℝ) =
    (integrationCochain (curvature χ).val).hom c - T.hom ((𝓒).d (k + 1) k c)

/-- For a real lift `T` of a differential character `χ`, the real cochain
`c ↦ ∫_c curv χ - T (∂c)` has integer values. -/
private theorem exists_intCast_eq_sub (χ : differentialCharacters I M k)
    (T : (𝓒).X k ⟶ ModuleCat.of ℤ ℝ) (hT : IsRealLift χ T) (c : (𝓒).X (k + 1)) :
    ∃ n : ℤ, (Int.castAddHom ℝ) n =
      (integrationCochain (curvature χ).val - (𝓒).d (k + 1) k ≫ T).hom c := by
  have h := apply_toCycles χ c
  rw [← hT, moduleCat_iCycles_toCycles_apply, eq_comm, UnitAddCircle.coe_eq_coe_iff] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by simpa using hn.symm⟩

/-- **The cocycle of a real lift.** For a real lift `T` of a differential character `χ`, the real
cochain `c ↦ ∫_c curv χ - T (∂c)` on the smooth singular `(k + 1)`-chains is an integral cocycle. -/
theorem exists_isLiftCocycle (χ : differentialCharacters I M k)
    (T : (𝓒).X k ⟶ ModuleCat.of ℤ ℝ) (hT : IsRealLift χ T) :
    ∃ x : (𝓛).cycles (k + 1), IsLiftCocycle χ T x := by
  -- The integer values give an integral cochain `u`.
  obtain ⟨u₀, hu₀, -⟩ := (AddMonoidHom.existsUnique_comp_eq_iff_of_injective
    (integrationCochain (curvature χ).val - (𝓒).d (k + 1) k ≫ T).hom.toAddMonoidHom
    (Int.castAddHom ℝ) Int.cast_injective).2 (exists_intCast_eq_sub χ T hT)
  let u : (𝓛).X (k + 1) := ModuleCat.ofHom { u₀ with map_smul' := map_intCast_smul u₀ ℤ ℤ }
  have hu (c : (𝓒).X (k + 1)) : ((u.hom c : ℤ) : ℝ) =
      (integrationCochain (curvature χ).val).hom c - T.hom ((𝓒).d (k + 1) k c) := by
    simpa [u] using DFunLike.congr_fun hu₀ c
  refine ⟨moduleCatCyclesMk 𝓛 u (k + 2) (CochainComplex.next ℕ (k + 1)) ?_, fun c ↦ ?_⟩
  · refine (ChainComplex.linearYonedaObj_d_apply (X := 𝓒) (k := ℤ) (Y := ModuleCat.of ℤ ℤ)
      (k + 1) (k + 2) u).trans (cochain_ext fun c ↦ ?_)
    apply Int.cast_injective (α := ℝ)
    rw [ModuleCat.comp_apply, hu, integrationCochain_d_apply
      ((curvature χ).isSmoothForm.of_le (by simp)), d_comp_d_apply, map_zero, sub_zero,
      (mem_closedForms I _).mp (curvature_mem_closedForms χ), integrationCochain_zero,
      cochain_hom_zero_apply]
    simp
  · rw [iCycles_moduleCatCyclesMk, hu]

/-- The class of the cocycle `c ↦ ∫_c curv χ - T (∂c)` does not depend on the real lift `T`: two
lifts differ on cycles by integers, and the resulting integral cochain on cycles extends to all
chains since the cycles split off. -/
private theorem homologyπ_eq_of_lift (χ : differentialCharacters I M k)
    {T T' : (𝓒).X k ⟶ ModuleCat.of ℤ ℝ} (hT : IsRealLift χ T) (hT' : IsRealLift χ T')
    {x x' : (𝓛).cycles (k + 1)} (hx : IsLiftCocycle χ T x) (hx' : IsLiftCocycle χ T' x') :
    (𝓛).homologyπ (k + 1) x = (𝓛).homologyπ (k + 1) x' := by
  -- The two lifts differ on cycles by integers, given by an integral cochain `n` on cycles.
  obtain ⟨n, hn, -⟩ := (AddMonoidHom.existsUnique_comp_eq_iff_of_injective
    ((𝓒).iCycles k ≫ (T' - T)).hom.toAddMonoidHom (Int.castAddHom ℝ) Int.cast_injective).2
    fun z ↦ by
      have h := (hT' z).trans (hT z).symm
      rw [UnitAddCircle.coe_eq_coe_iff] at h
      obtain ⟨m, hm⟩ := h
      exact ⟨m, by simpa using hm.symm⟩
  -- Extended by a retraction onto the cycles, `n` gives an integral cochain `m` on all chains.
  let m₀ : (𝓒).X k →+ ℤ := n.comp (retraction ((𝓒).iCycles k)).hom.toAddMonoidHom
  let m : (𝓛).X k := ModuleCat.ofHom { m₀ with map_smul' := map_intCast_smul m₀ ℤ ℤ }
  refine (moduleCat_homologyπ_eq_iff 𝓛 (CochainComplex.prev_nat_succ k) x x').2 ⟨m, ?_⟩
  refine (ChainComplex.linearYonedaObj_d_apply (X := 𝓒) (k := ℤ) (Y := ModuleCat.of ℤ ℤ) k (k + 1)
    m).trans (cochain_ext fun c ↦ ?_)
  apply Int.cast_injective (α := ℝ)
  have hr : (retraction ((𝓒).iCycles k)).hom ((𝓒).d (k + 1) k c) = (𝓒).toCycles (k + 1) k c := by
    rw [← moduleCat_iCycles_toCycles_apply]
    exact ConcreteCategory.congr_hom (IsSplitMono.id ((𝓒).iCycles k)) _
  have hm : ((m.hom ((𝓒).d (k + 1) k c) : ℤ) : ℝ) =
      ((𝓒).iCycles k ≫ (T' - T)).hom ((𝓒).toCycles (k + 1) k c) := by
    simpa [m, m₀, hr] using DFunLike.congr_fun hn ((𝓒).toCycles (k + 1) k c)
  rw [ModuleCat.comp_apply, hm, ModuleCat.comp_apply, moduleCat_iCycles_toCycles_apply,
    cochain_hom_sub_apply, Int.cast_sub, hx, hx']
  simp only [ModuleCat.hom_sub, LinearMap.sub_apply]
  ring

/-- The class of the cocycle `c ↦ ∫_c curv χ - T (∂c)` for a chosen real lift `T` of `χ`. -/
private def characteristicClassAux (χ : differentialCharacters I M k) : (𝓛).homology (k + 1) :=
  (𝓛).homologyπ (k + 1) (exists_isLiftCocycle χ _ (exists_cochain_lift χ).choose_spec).choose

private theorem characteristicClassAux_eq (χ : differentialCharacters I M k)
    (T : (𝓒).X k ⟶ ModuleCat.of ℤ ℝ) (hT : IsRealLift χ T) (x : (𝓛).cycles (k + 1))
    (hx : IsLiftCocycle χ T x) :
    characteristicClassAux χ = (𝓛).homologyπ (k + 1) x :=
  homologyπ_eq_of_lift χ (exists_cochain_lift χ).choose_spec hT
    (exists_isLiftCocycle χ _ (exists_cochain_lift χ).choose_spec).choose_spec hx

/-- The **characteristic class** of a differential character `χ` of degree `k` on a boundaryless
manifold, in the integral smooth singular cohomology `H^{k+1}_∞(M; ℤ)`: the class of the integral
cocycle `c ↦ ∫_c curv χ - T (∂c)` for any real cochain `T` lifting `χ`
(`TauCeti.differentialCharacters.characteristicClass_eq_homologyπ`). -/
def characteristicClass : differentialCharacters I M k →+ (𝓛).homology (k + 1) :=
  AddMonoidHom.mk' characteristicClassAux fun χ ψ ↦ by
    obtain ⟨T, hT⟩ := exists_cochain_lift χ
    obtain ⟨T', hT'⟩ := exists_cochain_lift ψ
    obtain ⟨x, hx⟩ := exists_isLiftCocycle χ T hT
    obtain ⟨x', hx'⟩ := exists_isLiftCocycle ψ T' hT'
    rw [characteristicClassAux_eq χ T hT x hx, characteristicClassAux_eq ψ T' hT' x' hx',
      ← map_add]
    refine characteristicClassAux_eq (χ + ψ) (T + T') (fun z ↦ ?_) (x + x') fun c ↦ ?_
    · simp [hT z, hT' z]
    · rw [map_add, cochain_hom_add_apply, Int.cast_add, hx, hx', map_add,
        SmoothForm.integrationCochain_add]
      simp only [ModuleCat.hom_add, LinearMap.add_apply]
      ring

/-- **The characteristic class through a real lift.** For any real cochain `T` on the smooth
singular integral `k`-chains lifting a differential character `χ` modulo `ℤ`, the characteristic
class of `χ` is the class of any integral cocycle `x` with `x c = ∫_c curv χ - T (∂c)`. -/
theorem characteristicClass_eq_homologyπ (χ : differentialCharacters I M k)
    (T : (𝓒).X k ⟶ ModuleCat.of ℤ ℝ) (hT : IsRealLift χ T) (x : (𝓛).cycles (k + 1))
    (hx : IsLiftCocycle χ T x) :
    characteristicClass χ = (𝓛).homologyπ (k + 1) x :=
  characteristicClassAux_eq χ T hT x hx

/-- **Characters of forms are topologically trivial.** The character `z ↦ ∫_z η mod ℤ` of a smooth
`k`-form `η` has characteristic class zero. -/
@[simp]
theorem characteristicClass_ofForm (η : SmoothForm I M ℝ k) :
    characteristicClass (ofForm η) = 0 := by
  rw [characteristicClass_eq_homologyπ (ofForm η) (integrationCochain η.val)
    (fun z ↦ (ofForm_apply η z).symm) 0 fun c ↦ ?_, map_zero]
  rw [curvature_ofForm, mextDerivₗ_apply,
    ← integrationCochain_d_apply (η.isSmoothForm.of_le (by simp)), map_zero,
    cochain_hom_zero_apply]
  simp

/-- A differential character whose characteristic class vanishes has a real lift `T` whose
coboundary is the integration cochain of its curvature. -/
private theorem exists_cochain_lift_d_comp_eq (χ : differentialCharacters I M k)
    (h : characteristicClass χ = 0) :
    ∃ T : (𝓒).X k ⟶ ModuleCat.of ℤ ℝ, IsRealLift χ T ∧
      integrationCochain (R := ℤ) (curvature χ).val = (𝓒).d (k + 1) k ≫ T := by
  obtain ⟨T, hT⟩ := exists_cochain_lift χ
  obtain ⟨x, hx⟩ := exists_isLiftCocycle χ T hT
  rw [characteristicClass_eq_homologyπ χ T hT x hx,
    moduleCat_homologyπ_eq_zero_iff 𝓛 (CochainComplex.prev_nat_succ k)] at h
  obtain ⟨n, hn⟩ := h
  -- Correct `T` by the integer cochain `n` whose coboundary is `x`.
  let n' : (𝓒).X k ⟶ ModuleCat.of ℤ ℤ := n
  refine ⟨T + n' ≫ ModuleCat.ofHom (Int.castAddHom ℝ).toIntLinearMap, fun z ↦ ?_,
    ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)⟩
  · rw [ModuleCat.hom_add, LinearMap.add_apply, AddCircle.coe_add, hT, add_eq_left,
      UnitAddCircle.coe_eq_zero_iff]
    exact ⟨n'.hom ((𝓒).iCycles k z), rfl⟩
  · have h := congrArg (fun y : (𝓛).X (k + 1) ↦ ((y.hom c : ℤ) : ℝ))
      (congrArg ((𝓛).iCycles (k + 1)) hn)
    dsimp only at h
    rw [ChainComplex.linearYonedaObj_iCycles_toCycles_apply, hx] at h
    -- `h` evaluates `∂ ≫ n` with `n` an element of the cochain module `(𝓛).X k`, whose carrier is
    -- the type of morphisms `(𝓒).X k ⟶ ℤ` only after unfolding `ModuleCat.of`. That term is not
    -- well typed at instance transparency, so `ModuleCat.hom_comp` does not rewrite it; `h'`
    -- restates `h` through the morphism `n'` by this definitional unfolding.
    have h' : ((n'.hom ((𝓒).d (k + 1) k c) : ℤ) : ℝ) =
        (integrationCochain (curvature χ).val).hom c - T.hom ((𝓒).d (k + 1) k c) := h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
      ModuleCat.hom_ofHom, AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom, h']
    ring

end Cocycle

section OfForm

variable [IsManifold I 2 M]

/-- **The kernel of the character of forms.** The character `z ↦ ∫_z η mod ℤ` of a smooth
`k`-form `η` vanishes exactly when `η` has integral periods. -/
theorem ker_ofForm : (ofForm (I := I) (M := M) (k := k)).ker = integralPeriodForms I M k := by
  ext η
  rw [AddMonoidHom.mem_ker, mem_integralPeriodForms_iff]
  refine ⟨fun h z ↦ ?_, fun h ↦ ?_⟩
  · have hz := congrArg (fun χ : differentialCharacters I M k ↦
      (χ : (𝓒).cycles k →+ UnitAddCircle) z) h
    simp only [ofForm_apply, ZeroMemClass.coe_zero, AddMonoidHom.zero_apply] at hz
    exact UnitAddCircle.coe_eq_zero_iff.1 hz
  · ext z
    obtain ⟨n, hn⟩ := h z
    rw [ofForm_apply, hn]
    simp

end OfForm

section Pullback

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [IsManifold J ∞ N] [BoundarylessManifold J N]
  {f : M → N}

/-- **Naturality of the characteristic class.** The characteristic class of the pullback of a
differential character along a smooth map `f` is the pullback along `f` of its characteristic
class in integral smooth singular cohomology. -/
@[simp]
theorem characteristicClass_pullback (hf : ContMDiff I J ∞ f)
    (χ : differentialCharacters J N k) :
    characteristicClass (pullback hf χ) =
      homologyMap (SSet.cochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (smoothSingularSubcomplexMap f hf)) (k + 1) (characteristicClass χ) := by
  obtain ⟨T, hT⟩ := exists_cochain_lift χ
  obtain ⟨x, hx⟩ := exists_isLiftCocycle χ T hT
  rw [characteristicClass_eq_homologyπ χ T hT x hx,
    ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply]
  refine characteristicClass_eq_homologyπ (pullback hf χ)
    ((SSet.chainComplexMap (smoothSingularSubcomplexMap f hf) (ModuleCat.of ℤ ℤ)).f k ≫ T)
    (fun z ↦ ?_) _ fun c ↦ ?_
  · rw [pullback_apply, ← hT, moduleCat_iCycles_cyclesMap_apply, ModuleCat.comp_apply]
  · have h := hx ((SSet.chainComplexMap (smoothSingularSubcomplexMap f hf)
      (ModuleCat.of ℤ ℤ)).f (k + 1) c)
    rw [Hom.comm_apply, integrationCochain_chainComplexMap_apply hf] at h
    rw [ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply, curvature_pullback,
      SmoothForm.coe_mpullback]
    exact h

end Pullback

end General

/-! The exactness and surjectivity of the characteristic class rest on the de Rham theorem, which
is stated for model spaces in `Type`. -/

section DeRham

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
  [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- The complex of smooth singular integral chains of `M`. -/
local notation "𝓒" => SSet.chainComplex (smoothSingularSubcomplex I M : SSet) (ModuleCat.of ℤ ℤ)

/-- The complex of integral cochains on the smooth singular chains of `M`. -/
local notation "𝓛" => _root_.ChainComplex.linearYonedaObj
  (SSet.chainComplex (smoothSingularSubcomplex I M : SSet) (ModuleCat.of ℤ ℤ)) ℤ (ModuleCat.of ℤ ℤ)

section Exact

/-- **Exactness at the characters.** On a finite-dimensional Hausdorff `σ`-compact boundaryless
manifold, the differential characters with characteristic class zero are exactly the characters
`z ↦ ∫_z η mod ℤ` of smooth `k`-forms `η`. -/
theorem exact_ofForm_characteristicClass :
    Function.Exact (ofForm (I := I) (M := M) (k := k)) characteristicClass := by
  intro χ
  refine ⟨fun h ↦ ?_, ?_⟩
  swap
  · rintro ⟨η, rfl⟩
    exact characteristicClass_ofForm η
  obtain ⟨T, hT, hφ⟩ := exists_cochain_lift_d_comp_eq χ h
  -- The curvature is exact, `curv χ = dη₁`, by the de Rham theorem.
  have hex := mem_exactForms_of_integrationCochain_eq_d_comp
    ⟨curvature χ, curvature_mem_closedForms χ⟩ T hφ
  simp only [exactForms_succ, LinearMap.mem_range] at hex
  obtain ⟨η₁, hη₁⟩ := hex
  -- The real cochain `T - ∫ η₁` vanishes on boundaries, so on cycles it is the integration cochain
  -- of a closed form `ψ`, and `χ` is the character of `η₁ + ψ`.
  obtain ⟨ψ, hψ⟩ := exists_closedForm_integrationCochain_iCycles_eq
    (T - integrationCochain (R := ℤ) η₁.val) fun c ↦ by
      rw [ModuleCat.hom_sub, LinearMap.sub_apply, ← ModuleCat.comp_apply, ← hφ,
        integrationCochain_d_apply (η₁.isSmoothForm.of_le (by simp)), ← mextDerivₗ_apply, hη₁,
        sub_self]
  refine ⟨η₁ + ψ.val, ?_⟩
  ext z
  rw [ofForm_apply, SmoothForm.integrationCochain_add, ← hT z, ModuleCat.hom_add,
    LinearMap.add_apply, hψ, ModuleCat.hom_sub, LinearMap.sub_apply, add_sub_cancel]

/-- **Surjectivity of the characteristic class.** On a finite-dimensional Hausdorff `σ`-compact
boundaryless manifold, every class in the integral smooth singular cohomology `H^{k+1}_∞(M; ℤ)` is
the characteristic class of a differential character. -/
theorem characteristicClass_surjective :
    Function.Surjective (characteristicClass (I := I) (M := M) (k := k)) := by
  intro y
  obtain ⟨x, rfl⟩ := moduleCat_homologyπ_surjective 𝓛 (k + 1) y
  let u : (𝓒).X (k + 1) ⟶ ModuleCat.of ℤ ℤ := (𝓛).iCycles (k + 1) x
  let uℝ : (𝓒).X (k + 1) ⟶ ModuleCat.of ℤ ℝ :=
    u ≫ ModuleCat.ofHom (Int.castAddHom ℝ).toIntLinearMap
  -- By de Rham's theorem the values of the cocycle `u` on cycles are the periods of a closed form
  -- `φ`.
  obtain ⟨φ, hφ⟩ := exists_closedForm_integrationCochain_iCycles_eq uℝ fun c ↦ by
    -- The cocycle `u` vanishes on boundaries.
    have h := congrArg (fun y : (𝓛).X (k + 2) ↦ y.hom c)
      (ChainComplex.d_comp_linearYonedaObj_iCycles (k + 1) (k + 2) x)
    simp only [uℝ, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact (congrArg (fun n : ℤ ↦ (n : ℝ)) h).trans Int.cast_zero
  -- The real cochain `∫ φ - u` vanishes on cycles, so it is the coboundary of a real cochain `T`,
  -- as `ℝ` is divisible.
  obtain ⟨T₀, hT₀⟩ := (AddMonoidHom.exists_comp_eq_iff_ker_le_ker_of_isDivisibleBy
    ((𝓒).d (k + 1) k).hom.toAddMonoidHom
    (integrationCochain (R := ℤ) φ.val.val - uℝ).hom.toAddMonoidHom).2 fun c hc ↦ by
      rw [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe] at hc
      have h := hφ (moduleCatCyclesMk _ c k (ChainComplex.next_nat_succ k) hc)
      rw [iCycles_moduleCatCyclesMk] at h
      rw [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe, ModuleCat.hom_sub,
        LinearMap.sub_apply, h, sub_self]
  let T : (𝓒).X k ⟶ ModuleCat.of ℤ ℝ :=
    ModuleCat.ofHom { T₀ with map_smul' := map_intCast_smul T₀ ℤ ℤ }
  have hT (c : (𝓒).X (k + 1)) :
      T.hom ((𝓒).d (k + 1) k c) = (integrationCochain (R := ℤ) φ.val.val - uℝ).hom c := by
    simpa [T] using DFunLike.congr_fun hT₀ c
  -- The character `z ↦ T z mod ℤ` has curvature `φ` and characteristic class `[u]`.
  have hχ (c : (𝓒).X (k + 1)) : ((T.hom ((𝓒).iCycles k ((𝓒).toCycles (k + 1) k c)) : ℝ) :
      UnitAddCircle) = ((integrationCochain φ.val.val).hom c : UnitAddCircle) := by
    rw [moduleCat_iCycles_toCycles_apply, hT, ModuleCat.hom_sub, LinearMap.sub_apply,
      AddCircle.coe_sub, sub_eq_self]
    exact UnitAddCircle.coe_eq_zero_iff.2 ⟨u.hom c, rfl⟩
  let χ : differentialCharacters I M k :=
    ⟨(QuotientAddGroup.mk' _).comp (T.hom.toAddMonoidHom.comp ((𝓒).iCycles k).hom.toAddMonoidHom),
      mem_differentialCharacters_iff.2 ⟨φ.val, hχ⟩⟩
  refine ⟨χ, characteristicClass_eq_homologyπ χ T (fun z ↦ rfl) x fun c ↦ ?_⟩
  rw [curvature_eq_of_forall hχ, hT, ModuleCat.hom_sub, LinearMap.sub_apply, sub_sub_cancel]
  -- `uℝ` is the cocycle `u` followed by the inclusion `ℤ → ℝ`; the cochain `u` is an element of
  -- the cochain module, so `ModuleCat.comp_apply` does not match it syntactically.
  rfl

end Exact

section SingularCohomology

/-- The **characteristic class** of a differential character `χ` of degree `k` in the integral
singular cohomology `H^{k+1}(M; ℤ)`: the class whose restriction to smooth singular chains is
`TauCeti.differentialCharacters.characteristicClass χ`, through the smoothing isomorphism
`TauCeti.smoothSingularCohomologyIso`. -/
def singularCharacteristicClass :
    differentialCharacters I M k →+
      (TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (k + 1) :=
  (smoothSingularCohomologyIso I M (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
    (k + 1)).inv.hom.toAddMonoidHom.comp characteristicClass

/-- Restricted to smooth singular chains, the singular characteristic class is the characteristic
class in smooth singular cohomology. -/
@[simp]
theorem homologyMap_singularCharacteristicClass (χ : differentialCharacters I M k) :
    homologyMap (SSet.cochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (smoothSingularSubcomplex I M).ι) (k + 1) (singularCharacteristicClass χ) =
        characteristicClass χ :=
  homologyMap_cochainComplexMap_smoothSingularCohomologyIso_inv_apply I M _ ℤ _ (k + 1) _

/-- Characters of forms have singular characteristic class zero. -/
@[simp]
theorem singularCharacteristicClass_ofForm (η : SmoothForm I M ℝ k) :
    singularCharacteristicClass (ofForm η) = 0 := by
  simp [singularCharacteristicClass]

/-- **Exactness at the characters, singular form.** On a finite-dimensional Hausdorff `σ`-compact
boundaryless manifold, the differential characters whose characteristic class in `H^{k+1}(M; ℤ)`
vanishes are exactly the characters of smooth `k`-forms. -/
theorem exact_ofForm_singularCharacteristicClass :
    Function.Exact (ofForm (I := I) (M := M) (k := k)) singularCharacteristicClass :=
  exact_ofForm_characteristicClass.comp_injective _
    (fun a b h ↦ by simpa using congrArg (smoothSingularCohomologyIso I M (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) (k + 1)).hom h)
    (map_zero (smoothSingularCohomologyIso I M (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (k + 1)).inv.hom)

/-- **Surjectivity of the characteristic class, singular form.** On a finite-dimensional Hausdorff
`σ`-compact boundaryless manifold, every class in `H^{k+1}(M; ℤ)` is the characteristic class of a
differential character. -/
theorem singularCharacteristicClass_surjective :
    Function.Surjective (singularCharacteristicClass (I := I) (M := M) (k := k)) :=
  fun y ↦ by
    obtain ⟨χ, hχ⟩ := characteristicClass_surjective
      ((smoothSingularCohomologyIso I M (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (k + 1)).hom y)
    refine ⟨χ, ?_⟩
    rw [singularCharacteristicClass, AddMonoidHom.comp_apply, hχ, LinearMap.toAddMonoidHom_coe]
    exact Iso.hom_inv_id_apply _ y

variable {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  [FiniteDimensional ℝ E'] [T2Space N] [SigmaCompactSpace N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] {f : M → N}

/-- **Naturality of the singular characteristic class.** The singular characteristic class of the
pullback of a differential character along a smooth map `f` is the pullback along `f` of its
singular characteristic class in `H^{k+1}(N; ℤ)`. -/
@[simp]
theorem singularCharacteristicClass_pullback (hf : ContMDiff I J ∞ f)
    (χ : differentialCharacters J N k) :
    singularCharacteristicClass (pullback hf χ) =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) (k + 1)
        (singularCharacteristicClass χ) := by
  rw [singularCharacteristicClass, AddMonoidHom.comp_apply, characteristicClass_pullback,
    singularCharacteristicClass, AddMonoidHom.comp_apply]
  exact ConcreteCategory.congr_hom (smoothSingularCohomologyIso_inv_naturality (ModuleCat.of ℤ ℤ)
    ℤ (ModuleCat.of ℤ ℤ) hf (k + 1)) (characteristicClass χ)

end SingularCohomology

end DeRham

end differentialCharacters

end TauCeti
