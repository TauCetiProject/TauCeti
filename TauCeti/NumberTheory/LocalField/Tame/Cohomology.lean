/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.Quotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.Evaluation
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Cocycle

/-!
# Continuous 1-cocycles of a local field with `p`-torsion-free coefficients

Let `K` be a nonarchimedean local field of residue characteristic `p = ringChar 𝓀[K]`, with
absolute Galois group `G_K = Field.absoluteGaloisGroup K`, inertia subgroup `I_K`, and wild
inertia subgroup `P_K`. Let `M` be a discrete `p`-torsion-free `G_K`-module (i.e. `p • m = 0`
implies `m = 0`) on which `P_K` acts trivially.

Because `P_K` is a pro-`p` group (`TauCeti.isProP_wildInertiaSubgroup`), every continuous
1-cocycle `c : Z1 G_K M` vanishes on `P_K` (`TauCeti.IsProP.apply_eq_zero_of_mem_Z1`) and factors
through the tame quotient `toTameQuotient K`. Consequently:

* If `c` vanishes on a topological generator `τ` of tame inertia, then `c` vanishes on all of
  `I_K` (`apply_eq_zero_of_mem_inertiaSubgroup_of_tameGenerator`).
* The evaluation map `c ↦ (c σ, c τ)` at an arithmetic Frobenius lift `σ` and a tame generator `τ`
  is injective on `Z1 G_K M` (`apply_prod_injective_of_isArithFrobeniusLift`), and in particular
  vanishing at `σ` and `τ` forces `c = 0`
  (`eq_zero_of_isArithFrobeniusLift_of_apply_tameGenerator_eq_zero`).
* The Iwasawa relation `σ τ σ⁻¹ = τ ^ q` in the tame quotient gives `c (σ τ) = c (τ ^ q σ)`, where
  `q = Nat.card 𝓀[K]` (`apply_mul_eq_apply_pow_mul_of_isArithFrobeniusLift`). When `I_K` acts
  trivially on `M`, it forces `σ • c τ = q • c τ`
  (`smul_apply_eq_natCard_smul_of_isArithFrobeniusLift_of_mem_inertiaSubgroup`).

## Main results

* `TauCeti.TameCohomology.apply_eq_zero_of_mem_wildInertiaSubgroup`: a continuous 1-cocycle with
  discrete `p`-torsion-free coefficients and trivial `P_K`-action vanishes on `P_K`.
* `TauCeti.TameCohomology.apply_eq_of_toTameQuotient_eq`: such a cocycle depends only on the image
  in `tameQuotient K`.
* `TauCeti.TameCohomology.apply_eq_zero_of_mem_inertiaSubgroup_of_tameGenerator`: vanishing on a
  tame generator forces vanishing on all of `I_K`.
* `TauCeti.TameCohomology.apply_prod_injective_of_isArithFrobeniusLift` and
  `TauCeti.TameCohomology.eq_zero_of_isArithFrobeniusLift_of_apply_tameGenerator_eq_zero`: a
  continuous 1-cocycle with discrete `p`-torsion-free coefficients and trivial `P_K`-action is
  determined by its values at an arithmetic Frobenius lift and a tame generator.
* `TauCeti.TameCohomology.apply_mul_eq_apply_pow_mul_of_isArithFrobeniusLift`: the Iwasawa
  relation on cocycles, `c (σ τ) = c (τ ^ q σ)` for `τ ∈ I_K`.
* `TauCeti.TameCohomology.smul_apply_eq_natCard_smul_of_isArithFrobeniusLift_of_mem_inertiaSubgroup`
  : when `I_K` acts trivially on `M`, `σ • c τ = Nat.card 𝓀[K] • c τ` for any arithmetic Frobenius
  lift `σ` and `τ ∈ I_K`.
* `apply_absoluteGaloisGroupRestrictEquiv_mul_eq_apply_pow_mul_of_isArithFrobeniusLift` and
  `eq_zero_of_isArithFrobeniusLift_of_apply_absoluteGaloisGroupRestrictEquiv_tameGenerator_eq_zero`:
  the Iwasawa relation and detection at `σ` and `τ` for cocycles of `Gal(Kˢ/K)`.
* `TauCeti.TameCohomology.mem_unramifiedH1_iff_evalCoinvariants_eq_zero`: for a discrete
  `p`-torsion-free module of `Gal(Kˢ/K)` with trivial `P_K`-action, a class of `H¹` is unramified
  exactly when its value at a tame generator `τ` vanishes in the coinvariants `M ⧸ (τ - 1) M`.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §2 (tame inertia and wild inertia).
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, (7.5.2)–(7.5.3).
-/

public section

open TauCeti TauCeti.ContCohomology groupCohomology
open scoped ValuativeRel

namespace TauCeti.TameCohomology

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (Field.absoluteGaloisGroup K) M] [DiscreteTopology M]

/-- **Wild inertia kills continuous 1-cocycles with `p`-torsion-free coefficients.** If `P_K` acts
trivially on the discrete `G_K`-module `M` and `M` has no `p`-torsion (`p = ringChar 𝓀[K]`), then
every continuous 1-cocycle `c : Z1 G_K M` vanishes on `P_K`. -/
theorem apply_eq_zero_of_mem_wildInertiaSubgroup
    (hP : ∀ g ∈ wildInertiaSubgroup K, ∀ m : M, g • m = m)
    (hM : ∀ m : M, ringChar 𝓀[K] • m = 0 → m = 0)
    (c : Z1 (Field.absoluteGaloisGroup K) M) {g : Field.absoluteGaloisGroup K}
    (hg : g ∈ wildInertiaSubgroup K) :
    (c : Field.absoluteGaloisGroup K → M) g = 0 :=
  (isProP_wildInertiaSubgroup K (ringChar 𝓀[K])).apply_eq_zero_of_mem_Z1 hP hM c hg

/-- A continuous 1-cocycle with `p`-torsion-free coefficients and trivial `P_K`-action is
right-invariant under `P_K`. -/
theorem apply_mul_eq_of_mem_wildInertiaSubgroup
    (hP : ∀ g ∈ wildInertiaSubgroup K, ∀ m : M, g • m = m)
    (hM : ∀ m : M, ringChar 𝓀[K] • m = 0 → m = 0)
    (c : Z1 (Field.absoluteGaloisGroup K) M) (g : Field.absoluteGaloisGroup K)
    {w : Field.absoluteGaloisGroup K} (hw : w ∈ wildInertiaSubgroup K) :
    (c : Field.absoluteGaloisGroup K → M) (g * w) = (c : Field.absoluteGaloisGroup K → M) g := by
  rw [(mem_Z1_iff.1 c.property).2 g w, apply_eq_zero_of_mem_wildInertiaSubgroup hP hM c hw,
    smul_zero, zero_add]

/-- A continuous 1-cocycle with `p`-torsion-free coefficients and trivial `P_K`-action depends only
on the image in `tameQuotient K`. -/
theorem apply_eq_of_toTameQuotient_eq
    (hP : ∀ g ∈ wildInertiaSubgroup K, ∀ m : M, g • m = m)
    (hM : ∀ m : M, ringChar 𝓀[K] • m = 0 → m = 0)
    (c : Z1 (Field.absoluteGaloisGroup K) M) {g₁ g₂ : Field.absoluteGaloisGroup K}
    (h : toTameQuotient K g₁ = toTameQuotient K g₂) :
    (c : Field.absoluteGaloisGroup K → M) g₁ = (c : Field.absoluteGaloisGroup K → M) g₂ := by
  have hw : g₁⁻¹ * g₂ ∈ wildInertiaSubgroup K := by
    rw [← toTameQuotient_eq_one_iff, map_mul, map_inv, h, inv_mul_cancel]
  have h1 := apply_mul_eq_of_mem_wildInertiaSubgroup hP hM c g₁ hw
  simpa using h1.symm

/-- **Tame generator detection on inertia.** If `c : Z1 G_K M` has discrete `p`-torsion-free
coefficients with trivial `P_K`-action and vanishes on a topological generator `τ` of tame inertia,
then `c` vanishes on the entire inertia subgroup `I_K`. -/
theorem apply_eq_zero_of_mem_inertiaSubgroup_of_tameGenerator
    (hP : ∀ g ∈ wildInertiaSubgroup K, ∀ m : M, g • m = m)
    (hM : ∀ m : M, ringChar 𝓀[K] • m = 0 → m = 0)
    (c : Z1 (Field.absoluteGaloisGroup K) M) (τ : inertiaSubgroup K)
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (hcτ : (c : Field.absoluteGaloisGroup K → M) τ = 0) {g : Field.absoluteGaloisGroup K}
    (hg : g ∈ inertiaSubgroup K) :
    (c : Field.absoluteGaloisGroup K → M) g = 0 := by
  have hc := mem_Z1_iff.1 c.property
  have hP_le : wildInertiaSubgroup K ≤ zeroLocus hc.2 :=
    fun _ hw ↦ (mem_zeroLocus hc.2).2 (apply_eq_zero_of_mem_wildInertiaSubgroup hP hM c hw)
  have hle : (Subgroup.zpowers (τ : Field.absoluteGaloisGroup K) ⊔
      wildInertiaSubgroup K).topologicalClosure ≤ zeroLocus hc.2 :=
    hc.2.topologicalClosure_le_zeroLocus hc.1
      (sup_le (Subgroup.zpowers_le.2 ((mem_zeroLocus hc.2).2 hcτ)) hP_le)
  rw [topologicalClosure_zpowers_sup_wildInertiaSubgroup hτ] at hle
  exact (mem_zeroLocus hc.2).1 (hle hg)

/-- **Injectivity of evaluation at a Frobenius lift and a tame generator.** Under the tame
hypotheses, the map `c ↦ (c σ, c τ)` from `Z1 G_K M` to `M × M` is injective. -/
theorem apply_prod_injective_of_isArithFrobeniusLift
    (hP : ∀ g ∈ wildInertiaSubgroup K, ∀ m : M, g • m = m)
    (hM : ∀ m : M, ringChar 𝓀[K] • m = 0 → m = 0)
    {σ : Field.absoluteGaloisGroup K} (hσ : IsArithFrobeniusLift K σ) (τ : inertiaSubgroup K)
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤) :
    Function.Injective (fun c : Z1 (Field.absoluteGaloisGroup K) M ↦
      ((c : Field.absoluteGaloisGroup K → M) σ, (c : Field.absoluteGaloisGroup K → M) τ)) := by
  intro c₁ c₂ h
  have htop : (Subgroup.closure ({σ, (τ : Field.absoluteGaloisGroup K)} ∪
      (wildInertiaSubgroup K : Set _))).topologicalClosure = ⊤ := by
    rw [Subgroup.closure_union, Subgroup.closure_eq]
    exact hσ.topologicalClosure_closure_sup_wildInertiaSubgroup hτ
  refine Subtype.ext (eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top
    c₁.property c₂.property htop ?_)
  rintro g ((rfl | rfl) | hg)
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · rw [apply_eq_zero_of_mem_wildInertiaSubgroup hP hM c₁ hg,
      apply_eq_zero_of_mem_wildInertiaSubgroup hP hM c₂ hg]

/-- **Frobenius and tame generator detection on `G_K`.** Under the tame hypotheses, a continuous
1-cocycle vanishing at an arithmetic Frobenius lift `σ` and at a tame generator `τ` is zero. -/
theorem eq_zero_of_isArithFrobeniusLift_of_apply_tameGenerator_eq_zero
    (hP : ∀ g ∈ wildInertiaSubgroup K, ∀ m : M, g • m = m)
    (hM : ∀ m : M, ringChar 𝓀[K] • m = 0 → m = 0)
    (c : Z1 (Field.absoluteGaloisGroup K) M) {σ : Field.absoluteGaloisGroup K}
    (hσ : IsArithFrobeniusLift K σ) (τ : inertiaSubgroup K)
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (hcσ : (c : Field.absoluteGaloisGroup K → M) σ = 0)
    (hcτ : (c : Field.absoluteGaloisGroup K → M) τ = 0) :
    c = 0 :=
  apply_prod_injective_of_isArithFrobeniusLift hP hM hσ τ hτ (Prod.ext hcσ hcτ)

/-- **The Iwasawa relation on cocycles.** Under the tame hypotheses, every continuous 1-cocycle
`c : Z1 G_K M` takes the same value at `σ τ` and at `τ ^ q σ`, for every arithmetic Frobenius lift
`σ` and every `τ ∈ I_K`, where `q = Nat.card 𝓀[K]`: the two elements have the same image in the
tame quotient. -/
theorem apply_mul_eq_apply_pow_mul_of_isArithFrobeniusLift
    (hP : ∀ g ∈ wildInertiaSubgroup K, ∀ m : M, g • m = m)
    (hM : ∀ m : M, ringChar 𝓀[K] • m = 0 → m = 0)
    (c : Z1 (Field.absoluteGaloisGroup K) M) {σ : Field.absoluteGaloisGroup K}
    (hσ : IsArithFrobeniusLift K σ) {τ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ inertiaSubgroup K) :
    (c : Field.absoluteGaloisGroup K → M) (σ * τ) =
      (c : Field.absoluteGaloisGroup K → M) (τ ^ Nat.card 𝓀[K] * σ) := by
  refine apply_eq_of_toTameQuotient_eq hP hM c ?_
  have h1 := congrArg (· * toTameQuotient K σ) (hσ.toTameQuotient_mul_toTameQuotient_mul_inv hτ)
  simpa [mul_assoc, map_mul, map_pow] using h1

/-- **The Iwasawa relation on cocycles with unramified action.** When `I_K` acts trivially on the
discrete `p`-torsion-free module `M`, every continuous 1-cocycle `c : Z1 G_K M` satisfies
`σ • c τ = q • c τ` for every arithmetic Frobenius lift `σ` and every `τ ∈ I_K`, where
`q = Nat.card 𝓀[K]`. -/
theorem smul_apply_eq_natCard_smul_of_isArithFrobeniusLift_of_mem_inertiaSubgroup
    (hI : ∀ g ∈ inertiaSubgroup K, ∀ m : M, g • m = m)
    (hM : ∀ m : M, ringChar 𝓀[K] • m = 0 → m = 0)
    (c : Z1 (Field.absoluteGaloisGroup K) M) {σ : Field.absoluteGaloisGroup K}
    (hσ : IsArithFrobeniusLift K σ) {τ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ inertiaSubgroup K) :
    σ • (c : Field.absoluteGaloisGroup K → M) τ =
      Nat.card 𝓀[K] • (c : Field.absoluteGaloisGroup K → M) τ := by
  have hc := mem_Z1_iff.1 c.property
  have heq := apply_mul_eq_apply_pow_mul_of_isArithFrobeniusLift
    (fun g hg ↦ hI g (wildInertiaSubgroup_le_inertiaSubgroup K hg)) hM c hσ hτ
  rw [hc.2 σ τ, hc.2 (τ ^ Nat.card 𝓀[K]) σ, hI _ (pow_mem hτ _),
    map_pow_of_smul_eq_self_of_mem_Z1 c.property (hI τ hτ),
    add_comm ((c : Field.absoluteGaloisGroup K → M) σ)] at heq
  exact add_right_cancel heq

section Unramified

variable {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DiscreteTopology N] [DistribMulAction (AbsoluteGaloisGroup K) N]
  [ContinuousSMul (AbsoluteGaloisGroup K) N]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [DiscreteTopology N]
  [ContinuousSMul (AbsoluteGaloisGroup K) N] in
/-- A continuous cocycle of `Gal(Kˢ/K)` is a continuous cocycle of `Field.absoluteGaloisGroup K`
acting through `TauCeti.absoluteGaloisGroupRestrictEquiv`. -/
private theorem exists_Z1_apply_eq_apply_absoluteGaloisGroupRestrictEquiv
    [DistribMulAction (Field.absoluteGaloisGroup K) N]
    (hs : ∀ (σ : Field.absoluteGaloisGroup K) (m : N),
      σ • m = absoluteGaloisGroupRestrictEquiv K σ • m)
    (c : Z1 (AbsoluteGaloisGroup K) N) :
    ∃ z : Z1 (Field.absoluteGaloisGroup K) N, ∀ σ : Field.absoluteGaloisGroup K,
      (z : Field.absoluteGaloisGroup K → N) σ =
        (c : AbsoluteGaloisGroup K → N) (absoluteGaloisGroupRestrictEquiv K σ) :=
  ⟨cocyclesMap1 _ N _ N (absoluteGaloisGroupRestrictEquiv K).toContinuousMonoidHom
      (AddMonoidHom.id N) continuous_id (fun σ m ↦ (hs σ m).symm) c,
    cocyclesMap1_apply _ _ _ _ _ _ _ _ c⟩

omit [ContinuousSMul (AbsoluteGaloisGroup K) N] in
/-- **The Iwasawa relation on cocycles of `Gal(Kˢ/K)`.** Let `N` be a discrete `Gal(Kˢ/K)`-module
without `p`-torsion (`p = ringChar 𝓀[K]`) on which wild inertia acts trivially. Every continuous
1-cocycle `c` takes the same value at `σ τ` and at `τ ^ q σ`, for every arithmetic Frobenius lift
`σ` and every `τ ∈ I_K`, where `q = Nat.card 𝓀[K]`. The group elements are read in `Gal(Kˢ/K)`
through `TauCeti.absoluteGaloisGroupRestrictEquiv`. -/
theorem apply_absoluteGaloisGroupRestrictEquiv_mul_eq_apply_pow_mul_of_isArithFrobeniusLift
    (hP : ∀ g ∈ wildInertiaSubgroup K, ∀ m : N, absoluteGaloisGroupRestrictEquiv K g • m = m)
    (hM : ∀ m : N, ringChar 𝓀[K] • m = 0 → m = 0) (c : Z1 (AbsoluteGaloisGroup K) N)
    {σ : Field.absoluteGaloisGroup K} (hσ : IsArithFrobeniusLift K σ)
    {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ inertiaSubgroup K) :
    (c : AbsoluteGaloisGroup K → N) (absoluteGaloisGroupRestrictEquiv K (σ * τ)) =
      (c : AbsoluteGaloisGroup K → N)
        (absoluteGaloisGroupRestrictEquiv K (τ ^ Nat.card 𝓀[K] * σ)) := by
  let : DistribMulAction (Field.absoluteGaloisGroup K) N :=
    DistribMulAction.compHom N (absoluteGaloisGroupRestrictEquiv K).toMonoidHom
  obtain ⟨z, hz⟩ := exists_Z1_apply_eq_apply_absoluteGaloisGroupRestrictEquiv
    (fun _ _ ↦ MulAction.compHom_smul_def _ _ _) c
  rw [← hz, ← hz]
  exact apply_mul_eq_apply_pow_mul_of_isArithFrobeniusLift
    (fun g hg m ↦ (MulAction.compHom_smul_def _ g m).trans (hP g hg m)) hM z hσ hτ

omit [ContinuousSMul (AbsoluteGaloisGroup K) N] in
/-- **Frobenius and tame generator detection on `Gal(Kˢ/K)`.** Let `N` be a discrete
`Gal(Kˢ/K)`-module without `p`-torsion (`p = ringChar 𝓀[K]`) on which wild inertia acts
trivially. A continuous 1-cocycle vanishing at an arithmetic Frobenius lift `σ` and at a tame
generator `τ` is zero. The group elements are read in `Gal(Kˢ/K)` through
`TauCeti.absoluteGaloisGroupRestrictEquiv`. -/
theorem
    eq_zero_of_isArithFrobeniusLift_of_apply_absoluteGaloisGroupRestrictEquiv_tameGenerator_eq_zero
    (hP : ∀ g ∈ wildInertiaSubgroup K, ∀ m : N, absoluteGaloisGroupRestrictEquiv K g • m = m)
    (hM : ∀ m : N, ringChar 𝓀[K] • m = 0 → m = 0) (c : Z1 (AbsoluteGaloisGroup K) N)
    {σ : Field.absoluteGaloisGroup K} (hσ : IsArithFrobeniusLift K σ) (τ : inertiaSubgroup K)
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (hcσ : (c : AbsoluteGaloisGroup K → N) (absoluteGaloisGroupRestrictEquiv K σ) = 0)
    (hcτ : (c : AbsoluteGaloisGroup K → N)
      (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)) = 0) :
    c = 0 := by
  let : DistribMulAction (Field.absoluteGaloisGroup K) N :=
    DistribMulAction.compHom N (absoluteGaloisGroupRestrictEquiv K).toMonoidHom
  obtain ⟨z, hz⟩ := exists_Z1_apply_eq_apply_absoluteGaloisGroupRestrictEquiv
    (fun _ _ ↦ MulAction.compHom_smul_def _ _ _) c
  have h0 := eq_zero_of_isArithFrobeniusLift_of_apply_tameGenerator_eq_zero
    (fun g hg m ↦ (MulAction.compHom_smul_def _ g m).trans (hP g hg m)) hM z hσ τ hτ
    ((hz σ).trans hcσ) ((hz τ).trans hcτ)
  ext g
  obtain ⟨σ', rfl⟩ := (absoluteGaloisGroupRestrictEquiv K).surjective g
  rw [← hz, h0, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, Pi.zero_apply, Pi.zero_apply]

/-- **Unramified classes are detected at a tame generator.** Let `N` be a discrete
`Gal(Kˢ/K)`-module without `p`-torsion (`p = ringChar 𝓀[K]`) on which wild inertia acts trivially,
and `τ` a topological generator of tame inertia. A class `x ∈ H¹(Gal(Kˢ/K), N)` is unramified
exactly when its value at `τ` vanishes in the coinvariants `N ⧸ (τ - 1) N`, that is, when `x` has a
cocycle representative vanishing at `τ` (`TauCeti.ContCohomology.H1.evalCoinvariants_eq_zero_iff`).
The group elements are read in `Gal(Kˢ/K)` through `TauCeti.absoluteGaloisGroupRestrictEquiv`. -/
theorem mem_unramifiedH1_iff_evalCoinvariants_eq_zero
    (hP : ∀ g ∈ wildInertiaSubgroup K, ∀ m : N, absoluteGaloisGroupRestrictEquiv K g • m = m)
    (hM : ∀ m : N, ringChar 𝓀[K] • m = 0 → m = 0) (τ : inertiaSubgroup K)
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (x : H1 (AbsoluteGaloisGroup K) N) :
    x ∈ unramifiedH1 K N ↔
      H1.evalCoinvariants (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K))
        x = 0 := by
  rw [mem_unramifiedH1_iff]
  refine (separableClosureInertiaSubgroup K).explicitRes1_eq_zero_iff_evalCoinvariants_eq_zero
    (absoluteGaloisGroupRestrictEquiv_mem_separableClosureInertiaSubgroup_iff.2 τ.property)
    fun z _ hz g hg ↦ ?_
  -- Read `z` as a cocycle of `Field.absoluteGaloisGroup K`.
  let : DistribMulAction (Field.absoluteGaloisGroup K) N :=
    DistribMulAction.compHom N (absoluteGaloisGroupRestrictEquiv K).toMonoidHom
  obtain ⟨z', hz'⟩ := exists_Z1_apply_eq_apply_absoluteGaloisGroupRestrictEquiv
    (fun _ _ ↦ MulAction.compHom_smul_def _ _ _) z
  obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv K).surjective g
  rw [← hz']
  exact apply_eq_zero_of_mem_inertiaSubgroup_of_tameGenerator
    (fun g hg m ↦ (MulAction.compHom_smul_def _ g m).trans (hP g hg m)) hM z' τ hτ
    ((hz' _).trans hz)
    (absoluteGaloisGroupRestrictEquiv_mem_separableClosureInertiaSubgroup_iff.1 hg)

end Unramified

end TauCeti.TameCohomology
