/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Cast.IsUnit
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TateModule.Kummer
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
import TauCeti.Algebra.Algebra.Units.Action
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.DegreeOne
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The adic Kummer map `Kˣ → H¹(G_K, ℤ_ℓ(1))`

Let `K` be a field with absolute Galois group `G_K`, and `ℓ` a natural number invertible in `K`. A
unit `a` of `K` has a compatible system of `ℓ`-power roots `α₀ = a`, `α₍ₙ₊₁₎ ^ ℓ = αₙ` in a
separable closure `Kˢ`, and `g ↦ (g αₙ / αₙ)ₙ` is a continuous `1`-cocycle of `G_K` with values in
`ℤ_ℓ(1) = lim μ_{ℓⁿ}(Kˢ)`. Its class is the **adic Kummer class** of `a`. It lives in the continuous
cohomology of the compact module `ℤ_ℓ(1)`, and its image in `H¹(G_K, μ_{ℓʳ})` is the Kummer class of
`a` of level `ℓʳ`.

Cohomology is taken here in its description by inhomogeneous cocycles, for which cup products and
corestriction are available with compact coefficients. For the canonical continuous cohomology of
the representation `TauCeti.compactTateCoefficients`, the isomorphism
`TauCeti.padicKummerCohomologyEquiv` identifies the whole of `H¹(G_K, ℤ_ℓ(1))` with the `ℓ`-adic
completion of `Kˣ`; its inverse and the adic Kummer map both reduce to the Kummer classes of level
`ℓʳ`.

## Main definitions

* `TauCeti.padicTateTwistKummerMap`: the adic Kummer map `Kˣ →* Multiplicative (H¹(G_K, ℤ_ℓ(1)))`.
* `TauCeti.tateTwistCoeffEquiv ℓ τ`: the isomorphism `ℤ_ℓ(1) ≃ ℤ_ℓ(1)` along an embedding
  `τ : Kˢ → Lˢ` of separable closures.
* `TauCeti.tateTwistProj`: the `G_K`-equivariant projection `ℤ_ℓ(1) → μ_{ℓʳ}`.

## Main results

* `TauCeti.padicTateTwistKummerMap_eq_mk`: any compatible system of roots computes the adic
  Kummer class.
* `TauCeti.explicitCoeff1_tateTwistProj_padicTateTwistKummerMap`: the reduction of the adic
  Kummer class to level `ℓʳ` is the Kummer class.
* `TauCeti.explicitCoeff1_kummerCoeffPow_explicitCoeff1_tateTwistProj`,
  `TauCeti.H1_padicTateTwist_ext`, `TauCeti.exists_forall_explicitCoeff1_tateTwistProj_eq`:
  `H¹(G_K, ℤ_ℓ(1))` is the inverse limit of the groups `H¹(G_K, μ_{ℓʳ})` along the power maps.
* `TauCeti.exists_padicTateTwistKummerMap_rootsOfUnity_eq_mk`: the adic Kummer class of an
  `ℓʳ`-th root of unity, computed from a lift to `ℤ_ℓ(1)`.
* `TauCeti.explicitMap1_padicTateTwistKummerMap`: the pullback of the adic Kummer class of `a ∈ Kˣ`
  along an embedding of separable closures is the adic Kummer class of the image of `a` in `Lˣ`.
* `TauCeti.exists_continuousMonoidHom_padicInt_eq_one_iff`: if `ℓ` is prime and `K` contains the
  `ℓ`-power roots of unity, there are a compatible system of `ℓ`-power roots of `a` in `Kˢ` and a
  continuous homomorphism `G_K → ℤ_ℓ` whose kernel is the subgroup fixing all these roots.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

variable (ℓ : ℕ) (K : Type*) [Field K]

/-- **The adic Kummer map** `Kˣ → H¹(G_K, ℤ_ℓ(1))`, for `ℓ` invertible in `K`. It sends `a` to the
class of `g ↦ (g αₙ / αₙ)ₙ` for any compatible system `α` of `ℓ`-power roots of `a`; see
`TauCeti.padicTateTwistKummerMap_eq_mk`. -/
def padicTateTwistKummerMap (hℓ : IsUnit (ℓ : K)) :
    Kˣ →* Multiplicative (H1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))) :=
  ((tateKummerMap (AbsoluteGaloisGroup K) (nsmul_unitsCoeff_surjective hℓ)).comp
    (baseUnitsEquivInvariants K).toAddMonoidHom).toMultiplicativeRight

variable {ℓ K}

/-- The adic Kummer map is the Kummer map of the `G_K`-module `(Kˢ)ˣ`, read through the
identification of its invariants with `Kˣ`. -/
theorem toAdd_padicTateTwistKummerMap (hℓ : IsUnit (ℓ : K)) (a : Kˣ) :
    (padicTateTwistKummerMap ℓ K hℓ a).toAdd =
      tateKummerMap (AbsoluteGaloisGroup K) (nsmul_unitsCoeff_surjective hℓ)
        (baseUnitsEquivInvariants K (.ofMul a)) :=
  (rfl)

/-- **The adic Kummer class is computed by any compatible system of roots**: if `α₀ = a` and
`α₍ₙ₊₁₎ ^ ℓ = αₙ`, written additively in `(Kˢ)ˣ`, then the class of `a` is represented by
`g ↦ (g αₙ / αₙ)ₙ`. -/
theorem padicTateTwistKummerMap_eq_mk (hℓ : IsUnit (ℓ : K)) {α : ℕ → UnitsCoeff K}
    (hα : ∀ n, ℓ • α (n + 1) = α n) (a : Kˣ)
    (h0 : α 0 = baseUnitsEquivInvariants K (.ofMul a)) :
    (padicTateTwistKummerMap ℓ K hℓ a).toAdd =
      (tateKummerCocycle hα (h0 ▸ (baseUnitsEquivInvariants K (.ofMul a)).property) :
        H1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))) :=
  (toAdd_padicTateTwistKummerMap hℓ a).trans (tateKummerMap_eq_mk _ hα _ h0)

/-- The projection `ℤ_ℓ(1) → μ_{ℓʳ}`, followed by the inclusion of `μ_{ℓʳ}` in `(Kˢ)ˣ`, is the
`r`-th component of a point of the Tate module. -/
@[simp]
theorem kummerCoeffIncl_padicTateTwistProj (r : ℕ) (x : PadicTateTwist ℓ (SeparableClosure K)) :
    kummerCoeffIncl K (ℓ ^ r) (PadicTateTwist.proj r x) = (TateModule.proj r x : UnitsCoeff K) :=
  Additive.toMul.injective <| by rw [toMul_kummerCoeffIncl, PadicTateTwist.coe_proj]

variable (ℓ K) in
/-- The `G_K`-equivariant projection `ℤ_ℓ(1) → μ_{ℓʳ}`. -/
def tateTwistProj (r : ℕ) :
    PadicTateTwist ℓ (SeparableClosure K) →+[AbsoluteGaloisGroup K] KummerCoeff K (ℓ ^ r) :=
  { PadicTateTwist.proj r with
    -- the underlying function of the additive map is `PadicTateTwist.proj r`
    map_smul' := fun g x ↦ PadicTateTwist.proj_galois_smul g x r }

@[simp]
theorem tateTwistProj_apply (r : ℕ) (x : PadicTateTwist ℓ (SeparableClosure K)) :
    tateTwistProj ℓ K r x = PadicTateTwist.proj r x :=
  (rfl)

/-- The projection `ℤ_ℓ(1) → μ_{ℓʳ}` is continuous. -/
theorem continuous_tateTwistProj (r : ℕ) : Continuous (tateTwistProj ℓ K r) :=
  (PadicTateTwist.isLocallyConstant_proj r).continuous.congr fun x ↦
    (tateTwistProj_apply r x).symm

/-- The projections `ℤ_ℓ(1) → μ_{ℓʳ}` are compatible with the power maps `μ_{ℓˢ} → μ_{ℓʳ}`,
`ζ ↦ ζ ^ (ℓˢ / ℓʳ)`, for `r ≤ s`. -/
@[simp]
theorem kummerCoeffPow_padicTateTwistProj {r s : ℕ} (h : r ≤ s)
    (x : PadicTateTwist ℓ (SeparableClosure K)) :
    kummerCoeffPow K (pow_dvd_pow ℓ h) (PadicTateTwist.proj s x) = PadicTateTwist.proj r x := by
  obtain rfl | hℓ := ℓ.eq_zero_or_pos
  · rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  refine Additive.toMul.injective (Subtype.ext ?_)
  rw [coe_toMul_kummerCoeffPow, Nat.pow_div h hℓ, PadicTateTwist.coe_proj,
    PadicTateTwist.coe_proj, TateModule.coe_proj_eq_pow_sub_nsmul x h, toMul_nsmul]

/-- **The reductions of a class in `H¹(G_K, ℤ_ℓ(1))` are compatible with the change of level**: for
`r ≤ s`, the power map `μ_{ℓˢ} → μ_{ℓʳ}` sends its image in `H¹(G_K, μ_{ℓˢ})` to its image in
`H¹(G_K, μ_{ℓʳ})`. -/
@[simp]
theorem explicitCoeff1_kummerCoeffPow_explicitCoeff1_tateTwistProj {r s : ℕ} (h : r ≤ s)
    (x : H1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))) :
    explicitCoeff1 _ _ (kummerCoeffPow K (pow_dvd_pow ℓ h)) continuous_of_discreteTopology
        (explicitCoeff1 _ _ (tateTwistProj ℓ K s) (continuous_tateTwistProj s) x) =
      explicitCoeff1 _ _ (tateTwistProj ℓ K r) (continuous_tateTwistProj r) x :=
  explicitCoeff1_explicitCoeff1 _ _ _ _ _ _ _ _
    (fun z ↦ by simpa only [tateTwistProj_apply] using kummerCoeffPow_padicTateTwistProj h z) x

/-- **The projection `ℤ_ℓ(1) → μ_{ℓʳ}` is surjective.** It is not necessary that `ℓ` is prime or
invertible in `K`, but the statement fails for `ℓ = 0`. -/
theorem tateTwistProj_surjective [NeZero ℓ] (r : ℕ) :
    Function.Surjective (tateTwistProj ℓ K r) := by
  have h (n : ℕ) : Function.Surjective (tateModuleTransition ℓ (UnitsCoeff K) n) := fun y ↦ by
    obtain ⟨z, hz⟩ := kummerCoeffPow_surjective (K := K) (pow_dvd_pow ℓ n.le_succ)
      (PadicTateTwist.levelAddEquivRootsOfUnity n y)
    have hy : (y : Additive (SeparableClosure K)ˣ) =
        .ofMul ((PadicTateTwist.levelAddEquivRootsOfUnity n y).toMul : (SeparableClosure K)ˣ) := by
      rw [← PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm, AddEquiv.symm_apply_apply]
    have he : ℓ ^ (n + 1) / ℓ ^ n = ℓ := by
      rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos (NeZero.pos ℓ) n)]
    refine ⟨(PadicTateTwist.levelAddEquivRootsOfUnity (n + 1)).symm z, Subtype.ext ?_⟩
    rw [tateModuleTransition_apply, PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm, hy, ← hz,
      coe_toMul_kummerCoeffPow, he, ofMul_pow]
  intro ζ
  obtain ⟨x, hx⟩ := TateModule.proj_surjective h r
    ((PadicTateTwist.levelAddEquivRootsOfUnity r).symm ζ)
  exact ⟨x, by rw [tateTwistProj_apply, PadicTateTwist.proj_def, hx, AddEquiv.apply_symm_apply]⟩

/-- The projections `ℤ_ℓ(1) → μ_{ℓʳ}` separate the points of `ℤ_ℓ(1)`. -/
private theorem eq_zero_of_forall_tateTwistProj_eq_zero
    {x : PadicTateTwist ℓ (SeparableClosure K)} (h : ∀ r, tateTwistProj ℓ K r x = 0) : x = 0 :=
  PadicTateTwist.ext fun r ↦ by rw [← tateTwistProj_apply, h, map_zero]

/-- **The first cohomology of `ℤ_ℓ(1)` is detected at finite level**: a class in `H¹(G_K, ℤ_ℓ(1))`
is determined by its images in the groups `H¹(G_K, μ_{ℓʳ})`. -/
theorem H1_padicTateTwist_ext {x y : H1 (AbsoluteGaloisGroup K)
      (PadicTateTwist ℓ (SeparableClosure K))}
    (h : ∀ r, explicitCoeff1 _ _ (tateTwistProj ℓ K r) (continuous_tateTwistProj r) x =
      explicitCoeff1 _ _ (tateTwistProj ℓ K r) (continuous_tateTwistProj r) y) : x = y := by
  obtain rfl | hℓ := eq_or_ne ℓ 0
  · exact Subsingleton.elim x y
  have : NeZero ℓ := ⟨hℓ⟩
  refine sub_eq_zero.1 <| H1.eq_zero_of_forall_explicitCoeff1_eq_zero (tateTwistProj ℓ K)
    continuous_tateTwistProj tateTwistProj_surjective ?_
    (fun _ ↦ eq_zero_of_forall_tateTwistProj_eq_zero)
    fun r ↦ by rw [map_sub, h, sub_self]
  exact Antitone.directed_ge fun r s hrs z hz ↦ by
    rw [AddMonoidHom.mem_ker, DistribMulActionHom.coe_fn_coe, tateTwistProj_apply] at hz ⊢
    rw [← kummerCoeffPow_padicTateTwistProj hrs, hz, map_zero]

/-- **Compatible classes at the levels `ℓʳ` come from `ℤ_ℓ(1)`**: a sequence of classes in the
groups `H¹(G_K, μ_{ℓʳ})` that is compatible with the power maps `μ_{ℓʳ⁺¹} → μ_{ℓʳ}` is the sequence
of images of a class in `H¹(G_K, ℤ_ℓ(1))`, which is unique by `TauCeti.H1_padicTateTwist_ext`. -/
theorem exists_forall_explicitCoeff1_tateTwistProj_eq
    (x : ∀ r, H1 (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r)))
    (hx : ∀ r, explicitCoeff1 _ _ (kummerCoeffPow K (pow_dvd_pow ℓ r.le_succ))
      continuous_of_discreteTopology (x (r + 1)) = x r) :
    ∃ y, ∀ r, explicitCoeff1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))
      (tateTwistProj ℓ K r) (continuous_tateTwistProj r) y = x r := by
  obtain rfl | hℓ := eq_or_ne ℓ 0
  · refine ⟨0, fun r ↦ ?_⟩
    rw [map_zero, ← hx r, explicitCoeff1_eq_zero, zero_apply]
    exact fun ζ ↦ Additive.toMul.injective <| Subtype.ext <| by
      have h0 : 0 ^ (r + 1) / 0 ^ r = 0 := by rw [zero_pow r.succ_ne_zero, Nat.zero_div]
      rw [coe_toMul_kummerCoeffPow, h0, pow_zero, toMul_zero, OneMemClass.coe_one]
  have : NeZero ℓ := ⟨hℓ⟩
  exact H1.exists_forall_explicitCoeff1_eq (tateTwistProj ℓ K) continuous_tateTwistProj
    tateTwistProj_surjective (fun r ↦ kummerCoeffPow K (pow_dvd_pow ℓ r.le_succ))
    (fun r y ↦ by
      simpa only [tateTwistProj_apply] using kummerCoeffPow_padicTateTwistProj r.le_succ y)
    (fun _ ↦ continuous_of_discreteTopology)
    (fun _ ↦ eq_zero_of_forall_tateTwistProj_eq_zero) x hx

/-- **The adic Kummer class reduces to the Kummer class** of every level `ℓʳ`. -/
theorem explicitCoeff1_tateTwistProj_padicTateTwistKummerMap (hℓ : IsUnit (ℓ : K)) (r : ℕ)
    (a : Kˣ) :
    explicitCoeff1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))
        (tateTwistProj ℓ K r) (continuous_tateTwistProj r)
        (padicTateTwistKummerMap ℓ K hℓ a).toAdd =
      (kummerMap K (ℓ ^ r) (hℓ.natCast_pow r) a).toAdd := by
  obtain ⟨α, h0, hα⟩ := exists_forall_smul_succ_eq (nsmul_unitsCoeff_surjective hℓ)
    (baseUnitsEquivInvariants K (.ofMul a) : UnitsCoeff K)
  have hroot : (α r).toMul ^ ℓ ^ r =
      Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a := by
    rw [← toMul_nsmul, pow_smul_eq_of_forall_smul_succ_eq hα, h0,
      toMul_coe_baseUnitsEquivInvariants, toMul_ofMul]
  rw [padicTateTwistKummerMap_eq_mk hℓ hα a h0, explicitCoeff1_mk,
    kummerMap_eq_kummerCocycleClass _ hroot, kummerCocycleClass_def]
  refine congrArg _ <| Subtype.ext <| funext fun g ↦ kummerCoeffIncl_injective K _ ?_
  rw [kummerCoeffIncl_kummerCocycle]
  -- `rw` cannot be used here: the equivariance proof inside `cocyclesMap1` is stated for `g • x`,
  -- not for `ContinuousMonoidHom.id _ g • x`
  refine (congrArg _ (cocyclesMap1_apply ..)).trans ?_
  simp

/-- **The adic Kummer class of a root of unity**: if `z ∈ ℤ_ℓ(1)` lifts `ζ ∈ μ_{ℓʳ}(K)`, then
`g z - z = ℓʳ c(g)` for a cocycle `c` representing the adic Kummer class of `ζ`. -/
theorem exists_padicTateTwistKummerMap_rootsOfUnity_eq_mk (hℓ : IsUnit (ℓ : K)) {r : ℕ}
    {ζ : rootsOfUnity (ℓ ^ r) K} {z : PadicTateTwist ℓ (SeparableClosure K)}
    (hz : PadicTateTwist.proj r z = baseRootsOfUnityEquivInvariants K (ℓ ^ r) (.ofMul ζ)) :
    ∃ c : Z1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K)),
      (padicTateTwistKummerMap ℓ K hℓ ζ).toAdd = (c : H1 (AbsoluteGaloisGroup K) _) ∧
      ∀ g, ℓ ^ r • (c : AbsoluteGaloisGroup K → PadicTateTwist ℓ (SeparableClosure K)) g =
        g • z - z := by
  have hz' : (TateModule.proj r z : UnitsCoeff K) = baseUnitsEquivInvariants K (.ofMul ζ) := by
    rw [← kummerCoeffIncl_padicTateTwistProj, hz]
    exact Additive.toMul.injective (Units.ext (by simp))
  obtain ⟨c, hc, hcz⟩ := exists_mk_eq_tateKummerMap (nsmul_unitsCoeff_surjective hℓ) z r
    (hz' ▸ (baseUnitsEquivInvariants K (.ofMul (ζ : Kˣ))).property)
  refine ⟨c, ?_, hcz⟩
  rw [toAdd_padicTateTwistKummerMap, hc]
  exact congrArg _ (Subtype.ext hz'.symm)

/-- **The adic Kummer map commutes with change of field**: for an extension `L/K`, algebraic or not,
the pullback of the adic Kummer class of `a ∈ Kˣ` along an embedding `τ : Kˢ → Lˢ` of separable
closures is the adic Kummer class of the image of `a` in `Lˣ`. -/
theorem explicitMap1_padicTateTwistKummerMap {L : Type*} [Field L] [Algebra K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (hℓ : IsUnit (ℓ : K)) (a : Kˣ) :
    explicitMap1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))
        (AbsoluteGaloisGroup L) (PadicTateTwist ℓ (SeparableClosure L)) (absoluteGaloisGroupMap τ)
        (TateModule.map (unitsCoeffBaseChange τ)) (TateModule.continuous_of_addMonoidHom _)
        (fun g x ↦ TateModule.map_smul_of_equivariant (unitsCoeffBaseChange_smul τ g) x)
        (padicTateTwistKummerMap ℓ K hℓ a).toAdd =
      (padicTateTwistKummerMap ℓ L (by simpa using hℓ.map (algebraMap K L))
        (Units.map (algebraMap K L) a)).toAdd := by
  rw [toAdd_padicTateTwistKummerMap, toAdd_padicTateTwistKummerMap]
  refine (explicitMap1_tateKummerMap _ _ _ _
    (unitsCoeffBaseChange_smul τ) _).trans (congrArg _ (Subtype.ext ?_))
  simp

section ChangeOfField

variable {L : Type*} [Field L] [Algebra K L] (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- Precomposing `τ` with an automorphism `h` of `Kˢ` over `K` precomposes the map
`ℤ_ℓ(1) → ℤ_ℓ(1)` along `τ` with the action of `h`. -/
theorem tateModuleMap_unitsCoeffBaseChange_comp (h : AbsoluteGaloisGroup K)
    (x : PadicTateTwist ℓ (SeparableClosure K)) :
    TateModule.map (unitsCoeffBaseChange
        (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K))) x =
      TateModule.map (unitsCoeffBaseChange τ) (h • x) :=
  TateModule.ext fun n ↦ Subtype.ext <| by simp [unitsCoeffBaseChange_comp]

/-- In a tower `K → L → M`, the map `ℤ_ℓ(1) → ℤ_ℓ(1)` along the composite embedding
`Kˢ → Lˢ → Mˢ` is the composite of the maps along the two embeddings. -/
theorem tateModuleMap_unitsCoeffBaseChange_compSeparableClosure {M : Type*} [Field M]
    [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (τ' : SeparableClosure L →ₐ[L] SeparableClosure M)
    (x : PadicTateTwist ℓ (SeparableClosure K)) :
    TateModule.map (unitsCoeffBaseChange (compSeparableClosure τ τ')) x =
      TateModule.map (unitsCoeffBaseChange τ') (TateModule.map (unitsCoeffBaseChange τ) x) :=
  TateModule.ext fun n ↦ Subtype.ext <| by simp [unitsCoeffBaseChange_compSeparableClosure]

variable (ℓ) in
/-- The isomorphism `ℤ_ℓ(1) ≃ ℤ_ℓ(1)` of topological groups along an embedding `τ : Kˢ → Lˢ` of
separable closures over `K`, for any extension `L / K`: `Kˢ` contains the roots of unity of `Lˢ`. -/
def tateTwistCoeffEquiv :
    PadicTateTwist ℓ (SeparableClosure K) ≃ₜ+ PadicTateTwist ℓ (SeparableClosure L) :=
  .ofBijectiveOfCompact (TateModule.map (unitsCoeffBaseChange τ))
    (TateModule.continuous_map _) <| by
      rw [unitsCoeffBaseChange_def]
      exact PadicTateTwist.map_bijective_of_isSepClosed
        (τ : SeparableClosure K →+* SeparableClosure L)

@[simp]
theorem tateTwistCoeffEquiv_apply (x : PadicTateTwist ℓ (SeparableClosure K)) :
    tateTwistCoeffEquiv ℓ τ x = TateModule.map (unitsCoeffBaseChange τ) x :=
  congrFun (ContinuousAddEquiv.coe_ofBijectiveOfCompact _ _ _) x

@[simp]
theorem tateTwistCoeffEquiv_symm_map (x : PadicTateTwist ℓ (SeparableClosure K)) :
    (tateTwistCoeffEquiv ℓ τ).symm (TateModule.map (unitsCoeffBaseChange τ) x) = x := by
  rw [← tateTwistCoeffEquiv_apply, ContinuousAddEquiv.symm_apply_apply]

@[simp]
theorem map_tateTwistCoeffEquiv_symm (x : PadicTateTwist ℓ (SeparableClosure L)) :
    TateModule.map (unitsCoeffBaseChange τ) ((tateTwistCoeffEquiv ℓ τ).symm x) = x := by
  rw [← tateTwistCoeffEquiv_apply, ContinuousAddEquiv.apply_symm_apply]

/-- The inverse of `tateTwistCoeffEquiv ℓ τ` is equivariant along
`absoluteGaloisGroupMap τ : G_L → G_K`. -/
theorem tateTwistCoeffEquiv_symm_smul (g : AbsoluteGaloisGroup L)
    (x : PadicTateTwist ℓ (SeparableClosure L)) :
    (tateTwistCoeffEquiv ℓ τ).symm (g • x) =
      absoluteGaloisGroupMap τ g • (tateTwistCoeffEquiv ℓ τ).symm x := by
  rw [ContinuousAddEquiv.symm_apply_eq, tateTwistCoeffEquiv_apply,
    TateModule.map_smul_of_equivariant (unitsCoeffBaseChange_smul τ g),
    map_tateTwistCoeffEquiv_symm]

end ChangeOfField

/-- **The Kummer homomorphism to `ℤ_ℓ`.** Let `ℓ` be a prime and `K` a field containing primitive
`ℓ ^ n`-th roots of unity for all `n`; in particular `ℓ` is invertible in `K`. For `a ∈ Kˣ` there
are a compatible system `α₀ = a`, `αₙ₊₁ ^ ℓ = αₙ` of `ℓ`-power roots of `a` in `Kˢ` and a continuous
homomorphism `φ : G_K → ℤ_ℓ` such that `φ g = 0` exactly when `g` fixes every `αₙ`. -/
theorem exists_continuousMonoidHom_padicInt_eq_one_iff [Fact ℓ.Prime]
    [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] (a : Kˣ) :
    ∃ (φ : AbsoluteGaloisGroup K →ₜ* Multiplicative ℤ_[ℓ]) (α : ℕ → SeparableClosure K),
      α 0 = algebraMap K (SeparableClosure K) a ∧ (∀ n, α (n + 1) ^ ℓ = α n) ∧
        ∀ g, φ g = 1 ↔ ∀ n, g (α n) = α n := by
  have hℓ : IsUnit (ℓ : K) := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (ℓ ^ 1)
    simpa using hζ.neZero'.ne
  obtain ⟨α, hα0, hα⟩ := exists_forall_smul_succ_eq (nsmul_unitsCoeff_surjective hℓ)
    (baseUnitsEquivInvariants K (.ofMul a) : UnitsCoeff K)
  have (n : ℕ) : HasEnoughRootsOfUnity (SeparableClosure K) (ℓ ^ n) :=
    .of_injective (algebraMap K (SeparableClosure K)).injective
  obtain ⟨e⟩ := PadicTateTwist.nonempty_continuousAddEquiv ℓ (SeparableClosure K)
  let c : AbsoluteGaloisGroup K →ₜ* Multiplicative (PadicTateTwist ℓ (SeparableClosure K)) :=
    (Z1EquivOfSmulEqSelf PadicTateTwist.galois_smul_eq_self
      (tateKummerCocycle hα (hα0 ▸ (baseUnitsEquivInvariants K (.ofMul a)).property))).toMul
  refine ⟨e.toMultiplicative.toContinuousMonoidHom.comp c, fun n ↦ (α n).toMul, by simp [hα0],
    fun n ↦ by simp [← hα n], fun g ↦ ?_⟩
  refine (map_eq_one_iff e.toMultiplicative e.toMultiplicative.injective).trans ?_
  -- the coercion of `c` to a function is the one of `Z1EquivOfSmulEqSelf_apply`
  change c g = 1 ↔ _
  rw [Z1EquivOfSmulEqSelf_apply, ofAdd_eq_one, TateModule.ext_iff]
  refine forall_congr' fun n ↦ ?_
  simp only [Subtype.ext_iff, coe_proj_tateKummerCocycle, map_zero, ZeroMemClass.coe_zero,
    sub_eq_zero, Additive.ext_iff, Units.ext_iff, AlgEquiv.coe_toMul_smul]

end TauCeti

end
