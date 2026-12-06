/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.RepresentationTheory.GaloisDescent.Discrete

/-!
# Galois descent for Hodge–Tate maps and Hodge–Tate jumps

Let `L` be a field between `ℚ_p` and `PadicAlgCl p` with `PadicAlgCl p / L` Galois, and write
`j_L := AlgEquiv.restrictScalarsHom ℚ_[p] : Gal(PadicAlgCl p / L) →* Gal(PadicAlgCl p / ℚ_p)`.
Given an `R`-linear representation `ρ` of `Gal(PadicAlgCl p / L)` on an `R`-module `T`, a ring
homomorphism `γ : R →+* ℂ_p` whose image is fixed pointwise by `Gal(PadicAlgCl p / L)`, and an
integer `u : ℤ`, we define the `L`-vector space `PadicComplex.hodgeTateInvariants L ρ γ u` of
global weight-`u` Hodge–Tate maps: the `γ`-semilinear maps `f : T →ₛₗ[γ] ℂ_p` satisfying

`f (ρ g x) = χ(j_L g) ^ (-u) · (j_L g) (f x)`

for all `g : Gal(PadicAlgCl p / L)` and `x : T`. Under the identification
`(T →ₛₗ[γ] ℂ_p) ≃ (ℂ_p ⊗_{R, γ} T)^∨`, this is the invariant space `W_γ^∨{-u}` of
`CrystallineRepresentationsAndKisinModules` §7.3(a).

Every element of `hodgeTateInvariants L ρ γ u` lies in `hodgeTateMaps j_L ρ γ u`, giving a
canonical `PadicAlgCl p`-linear scalar-extension map

`PadicAlgCl p ⊗[L] hodgeTateInvariants L ρ γ u →ₗ[PadicAlgCl p] hodgeTateMaps j_L ρ γ u`.

When `T` is finitely generated over `R` (`[Module.Finite R T]`) and `Gal(PadicAlgCl p / L)` fixes
`γ(R)` pointwise, the twisted contragredient action `hodgeTateMaps.twistedAction` of
`Gal(PadicAlgCl p / L)` on `hodgeTateMaps j_L ρ γ u` is semilinear over `PadicAlgCl p` and smooth
for the Krull topology, with invariant space `hodgeTateInvariants L ρ γ u`. Smooth semilinear
Galois descent (`TauCeti.GaloisDescent.liftBaseChange_invariants_bijective`) therefore shows that
the scalar-extension map is a `PadicAlgCl p`-linear equivalence
(`PadicComplex.hodgeTateMaps.descentEquiv`), and taking `finrank` yields
`hodgeTateJump j_L ρ γ u = Module.finrank L (hodgeTateInvariants L ρ γ u)`
(`PadicComplex.hodgeTateJump_eq_finrank_hodgeTateInvariants`).

## Main definitions

* `PadicComplex.hodgeTateInvariants`: the `L`-subspace of `T →ₛₗ[γ] ℂ_p` (with scalars restricted
  from `PadicAlgCl p` to `L`) of global weight-`u` Hodge–Tate maps for `Gal(PadicAlgCl p / L)`.
* `PadicComplex.hodgeTateMaps.twistedAction`: the twisted contragredient `g`-semilinear action of
  `g : Gal(PadicAlgCl p / L)` on `hodgeTateMaps j_L ρ γ u`.
* `PadicComplex.hodgeTateMaps.descentMap`: the canonical `PadicAlgCl p`-linear map
  `PadicAlgCl p ⊗[L] hodgeTateInvariants L ρ γ u →ₗ[PadicAlgCl p] hodgeTateMaps j_L ρ γ u`.
* `PadicComplex.hodgeTateMaps.descentEquiv`: the `PadicAlgCl p`-linear Galois-descent equivalence
  `PadicAlgCl p ⊗[L] hodgeTateInvariants L ρ γ u ≃ₗ[PadicAlgCl p] hodgeTateMaps j_L ρ γ u`.

## Main results

* `AlgEquiv.continuous_restrictScalarsHom`: continuity of restriction of scalars
  `Gal(E / L) →* Gal(E / K)` for the Krull topology on an algebraic tower `E / L / K`.
* `TauCeti.GaloisDescent.bijective_of_smooth_semilinear`: smooth semilinear Galois descent from a
  `Gal(E / k)`-semilinear group action `act g : V →ₛₗ[g.toRingHom] V` without requiring a
  pre-existing `Module k V` instance.
* `PadicComplex.mem_hodgeTateInvariants`, `PadicComplex.hodgeTateInvariants.mem_hodgeTateMaps`:
  membership characterization of `hodgeTateInvariants` and inclusion into `hodgeTateMaps`.
* `PadicComplex.hodgeTateMaps.twistedAction_one`, `PadicComplex.hodgeTateMaps.twistedAction_mul`,
  `PadicComplex.hodgeTateMaps.eventually_twistedAction_eq`,
  `PadicComplex.hodgeTateMaps.forall_twistedAction_eq_iff`: group-action, Krull-smoothness, and
  invariants properties of `twistedAction`.
* `PadicComplex.hodgeTateMaps.descentMap_tmul`, `PadicComplex.hodgeTateMaps.descentMap_bijective`,
  `PadicComplex.hodgeTateMaps.descentEquiv_tmul`: action and bijectivity of Galois descent on
  Hodge–Tate maps.
* `PadicComplex.hodgeTateJump_eq_finrank_hodgeTateInvariants`: equality
  `hodgeTateJump j_L ρ γ u = Module.finrank L (hodgeTateInvariants L ρ γ u)`.
-/

public section

open Topology Filter Module
open scoped TensorProduct

/-- Restriction of scalars `Gal(E / L) →* Gal(E / K)` is continuous for the Krull topology
whenever `E / K` is algebraic. -/
theorem AlgEquiv.continuous_restrictScalarsHom (K L E : Type*) [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E] [Algebra.IsIntegral K E] :
    Continuous (AlgEquiv.restrictScalarsHom K : (E ≃ₐ[L] E) →* (E ≃ₐ[K] E)) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨F, hFfin, hFs⟩ := (krullTopology_mem_nhds_one_iff K E s).mp hs
  have : FiniteDimensional K F := hFfin
  let b := Module.finBasis K F
  let S : Set E := Set.range fun i ↦ (b i : E)
  have : Finite S := (Set.finite_range _).to_subtype
  let F' : IntermediateField L E := IntermediateField.adjoin L S
  have : FiniteDimensional L F' :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsIntegral.isIntegral (R := K) x).tower_top
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (F'.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun g hg ↦ hFs ?_
  rintro ⟨x, hx⟩
  have hfix : ∀ y : F, (AlgEquiv.restrictScalarsHom K g) • (y : E) = (y : E) := fun y ↦ by
    have hy : y ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp) (fun y₁ y₂ _ _ hy₁ hy₂ ↦ ?_)
      (fun r y₁ _ hy₁ ↦ ?_) hy
    · rintro _ ⟨i, rfl⟩
      exact hg ⟨(b i : E), IntermediateField.subset_adjoin L S ⟨i, rfl⟩⟩
    · simp only [IntermediateField.coe_add, AlgEquiv.smul_def, map_add] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]
    · simp only [IntermediateField.coe_smul, AlgEquiv.smul_def, map_smul] at hy₁ ⊢
      rw [hy₁]
  exact hfix ⟨x, hx⟩

/-- **Smooth semilinear Galois descent from a `Gal(E/k)`-semilinear group action.** For a Galois
extension `E / k`, if `act g : V →ₛₗ[g.toRingHom] V` is a smooth left group action on an
`E`-vector space `V` whose invariants are the image of an injective `k`-linear map `incl : W →+ V`,
then any `E`-linear map `Φ : E ⊗[k] W →ₗ[E] V` with `Φ (a ⊗ₜ w) = a • incl w` is bijective. -/
theorem TauCeti.GaloisDescent.bijective_of_smooth_semilinear
    {k E V W : Type*} [Field k] [Field E] [Algebra k E] [IsGalois k E]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W]
    (act : ∀ g : E ≃ₐ[k] E, V →ₛₗ[g.toRingHom] V)
    (h1 : ∀ v, act 1 v = v) (hmul : ∀ g₁ g₂ v, act (g₁ * g₂) v = act g₁ (act g₂ v))
    (hsm : ∀ v, ∀ᶠ g in 𝓝 (1 : E ≃ₐ[k] E), act g v = v)
    (incl : W →+ V) (hinj : Function.Injective incl)
    (hlin : ∀ (c : k) (w : W), incl (c • w) = algebraMap k E c • incl w)
    (hinv : ∀ v, (∀ g, act g v = v) ↔ v ∈ Set.range incl)
    (Φ : E ⊗[k] W →ₗ[E] V) (hΦ : ∀ (a : E) (w : W), Φ (a ⊗ₜ[k] w) = a • incl w) :
    Function.Bijective Φ := by
  let : Module k V := Module.compHom V (algebraMap k E)
  have : IsScalarTower k E V := ⟨fun c a v ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let σ : Representation k (E ≃ₐ[k] E) V :=
    { toFun := fun g ↦
        { toFun := act g
          map_add' := map_add (act g)
          map_smul' := fun c v ↦ by
            have h := map_smulₛₗ (act g) (algebraMap k E c) v
            have hc : g.toRingHom (algebraMap k E c) = algebraMap k E c := g.commutes c
            rw [hc] at h
            exact h }
      map_one' := LinearMap.ext h1
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun v ↦ by
        rw [mul_apply_eq_comp]
        exact hmul g₁ g₂ v }
  have : σ.IsSmooth := by
    rw [Representation.isSmooth_iff_forall_mem_smoothVectors]
    intro v
    rw [Representation.mem_smoothVectors_iff]
    refine Subgroup.isOpen_of_mem_nhds (σ.stabilizer v) (g := 1) ?_
    filter_upwards [hsm v] with g hg
    exact σ.mem_stabilizer.mpr hg
  have hbij := TauCeti.GaloisDescent.liftBaseChange_invariants_bijective (ρ := σ) fun g a v ↦
    map_smulₛₗ (act g) a v
  let e : W ≃ₗ[k] σ.invariants := LinearEquiv.ofBijective
    { toFun := fun w ↦ ⟨incl w, (σ.mem_invariants _).mpr ((hinv _).mpr ⟨w, rfl⟩)⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (map_add incl w₁ w₂)
      map_smul' := fun c w ↦ Subtype.ext (hlin c w) }
    ⟨fun w₁ w₂ h ↦ hinj (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
      obtain ⟨w, hw⟩ := (hinv v).mp ((σ.mem_invariants v).mp hv)
      exact ⟨w, Subtype.ext hw⟩⟩
  have hcomp : (Φ : _ → _) =
      (σ.invariants.subtype.liftBaseChange E) ∘ (e.lTensor E) := by
    funext z
    refine TensorProduct.inductionOn z (fun a w ↦ ?_) fun z₁ z₂ h₁ h₂ ↦ by
      simp only [Function.comp_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    simp only [hΦ, Function.comp_apply, LinearEquiv.lTensor_tmul, LinearMap.liftBaseChange_tmul,
      Submodule.coe_subtype]
    rfl
  rw [hcomp]
  exact hbij.comp (e.lTensor E).bijective

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
  [Algebra L (PadicAlgCl p)] [IsScalarTower ℚ_[p] L (PadicAlgCl p)]
  {R T : Type*} [CommSemiring R] [AddCommMonoid T] [Module R T]

/-- The `L`-vector space of global weight-`u` Hodge–Tate maps for `Gal(PadicAlgCl p / L)`:
the `γ`-semilinear maps `f : T →ₛₗ[γ] ℂ_p` (viewed in `RestrictScalars L (PadicAlgCl p)`)
satisfying `f (ρ g x) = χ(j_L g) ^ (-u) · (j_L g) (f x)` for all `g : Gal(PadicAlgCl p / L)` and
`x : T`. -/
noncomputable def hodgeTateInvariants
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p]) (u : ℤ) :
    Submodule L (RestrictScalars L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p])) where
  carrier := {f | ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
    (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f) (ρ g x) =
      twist (-u) (AlgEquiv.restrictScalarsHom ℚ_[p] g).toRingEquiv *
        (AlgEquiv.restrictScalarsHom ℚ_[p] g) •
          (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f) x}
  zero_mem' _ _ := by simp
  add_mem' hf hf' g x := by
    simp only [map_add, LinearMap.add_apply, hf g x, hf' g x, algEquiv_smul_add, mul_add]
  smul_mem' c f hf g x := by
    have hc : (AlgEquiv.restrictScalarsHom ℚ_[p] g) •
        (algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap L (PadicAlgCl p) c)) =
        algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap L (PadicAlgCl p) c) := by
      rw [← coe_eq, AlgEquiv.restrictScalarsHom_apply, UniformSpace.Completion.algEquiv_smul_coe]
      congr 1
      exact g.commutes c
    have hsm : (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) (c • f)) =
        algebraMap L (PadicAlgCl p) c •
          (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f) := rfl
    simp only [hsm, LinearMap.smul_apply, Algebra.smul_def, hf g x, algEquiv_smul_mul, hc]
    ring

variable {L} in
/-- Characterization of membership in `hodgeTateInvariants`. -/
theorem mem_hodgeTateInvariants
    {ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T} {γ : R →+* ℂ_[p]} {u : ℤ}
    {f : RestrictScalars L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p])} :
    f ∈ hodgeTateInvariants L ρ γ u ↔
      ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
        (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f) (ρ g x) =
          twist (-u) (AlgEquiv.restrictScalarsHom ℚ_[p] g).toRingEquiv *
            (AlgEquiv.restrictScalarsHom ℚ_[p] g) •
              (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f) x :=
  Iff.rfl

variable {L} in
/-- Every global weight-`u` Hodge–Tate map lies in `hodgeTateMaps`. -/
theorem hodgeTateInvariants.mem_hodgeTateMaps
    {ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T} {γ : R →+* ℂ_[p]} {u : ℤ}
    {f : RestrictScalars L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p])}
    (hf : f ∈ hodgeTateInvariants L ρ γ u) :
    RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f ∈
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u :=
  PadicComplex.mem_hodgeTateMaps.mpr fun x ↦ Eventually.of_forall fun g ↦ hf g x

namespace hodgeTateMaps

/-- The twisted contragredient `g`-semilinear action of `g : Gal(PadicAlgCl p / L)` on
`hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u`, sending `f` to
`x ↦ χ(j_L g) ^ (-u) · (j_L g) (f (ρ g⁻¹ x))`. -/
noncomputable def twistedAction
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) :
    hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u →ₛₗ[g.toRingHom]
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u :=
  let jL : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  { toFun := fun f ↦
      ⟨{ toFun := fun x ↦ twist (-u) (jL g).toRingEquiv * jL g • f.val (ρ g⁻¹ x)
         map_add' := fun x y ↦ by simp only [map_add, algEquiv_smul_add, mul_add]
         map_smul' := fun r x ↦ by
           have hγr : jL g • γ r = γ r := hγ g r
           simp only [map_smul, map_smulₛₗ, smul_eq_mul, algEquiv_smul_mul, hγr]
           ring },
       PadicComplex.mem_hodgeTateMaps.mpr fun x ↦ by
         have hconj : Tendsto (fun h : PadicAlgCl p ≃ₐ[L] PadicAlgCl p ↦ g⁻¹ * h * g)
             (comap jL (𝓝 1)) (comap jL (𝓝 1)) := by
           rw [tendsto_comap_iff]
           have hc : Continuous (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
               (jL g)⁻¹ * τ * jL g) :=
             (continuous_const.mul continuous_id).mul continuous_const
           have h1 : (jL g)⁻¹ * (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) * jL g = 1 := by simp
           exact ((h1 ▸ hc.continuousAt.tendsto).comp tendsto_comap).congr fun h ↦ by
             simp [map_mul, map_inv]
         filter_upwards [hconj.eventually ((PadicComplex.mem_hodgeTateMaps.mp f.property)
           (ρ g⁻¹ x))] with h hh
         have hmul : ρ g⁻¹ (ρ h x) = ρ (g⁻¹ * h * g) (ρ g⁻¹ x) := by
           rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
           simp [mul_assoc]
         rw [LinearMap.coe_mk, AddHom.coe_mk, hmul, hh]
         have htw : twist (-u) (jL (g⁻¹ * h * g)).toRingEquiv =
             twist (-u) (jL h).toRingEquiv := by
           simp only [map_mul, map_inv, twist_algEquiv_mul, mul_assoc]
           have hinv : twist (-u) (jL g)⁻¹.toRingEquiv = twist u (jL g).toRingEquiv := by
             have hre : (jL g)⁻¹.toRingEquiv = (jL g).toRingEquiv⁻¹ := rfl
             rw [hre, twist_inv, neg_neg]
           rw [hinv, mul_left_comm (twist u _), twist_mul_twist_neg, mul_one]
         have hsm : jL g • (jL (g⁻¹ * h * g) • f.val (ρ g⁻¹ x)) =
             jL h • (jL g • f.val (ρ g⁻¹ x)) := by
           rw [← algEquiv_mul_smul, ← algEquiv_mul_smul, ← map_mul, ← map_mul]
           simp [mul_assoc]
         simp only [algEquiv_smul_mul, smul_twist]
         dsimp only [jL] at htw hsm ⊢
         rw [htw, hsm]
         ring⟩
    map_add' := fun f₁ f₂ ↦ by
      ext x
      simp only [Submodule.coe_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
        algEquiv_smul_add, mul_add]
    map_smul' := fun a f ↦ by
      ext x
      have hga : g.toRingEquiv.toRingHom a = g a := rfl
      simp only [SetLike.val_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Algebra.smul_def, algEquiv_smul_mul, ← coe_eq, jL, AlgEquiv.restrictScalarsHom_apply,
        UniformSpace.Completion.algEquiv_smul_coe, AlgEquiv.coe_restrictScalars, hga]
      ring }

/-- Evaluation formula for `twistedAction`. -/
@[simp]
theorem twistedAction_apply
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p)
    (f : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) (x : T) :
    (twistedAction L ρ γ hγ u g f).val x =
      twist (-u) (AlgEquiv.restrictScalarsHom ℚ_[p] g).toRingEquiv *
        (AlgEquiv.restrictScalarsHom ℚ_[p] g) • f.val (ρ g⁻¹ x) := by
  rfl

/-- `twistedAction` at `1` is the identity. -/
@[simp]
theorem twistedAction_one
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (f : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) :
    twistedAction L ρ γ hγ u 1 f = f := by
  ext x
  rw [twistedAction_apply]
  simp only [map_one, inv_one, algEquiv_one_smul]
  have h1 : (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv = 1 := rfl
  rw [h1, twist_one, one_mul]
  rfl

/-- `twistedAction` is a left group action. -/
theorem twistedAction_mul
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (g₁ g₂ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p)
    (f : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) :
    twistedAction L ρ γ hγ u (g₁ * g₂) f =
      twistedAction L ρ γ hγ u g₁ (twistedAction L ρ γ hγ u g₂ f) := by
  ext x
  simp only [twistedAction_apply, mul_inv_rev, map_mul, mul_apply_eq_comp,
    twist_algEquiv_mul, algEquiv_smul_mul, smul_twist, algEquiv_mul_smul]
  ring

/-- When `T` is finitely generated over `R`, every `f ∈ hodgeTateMaps` is fixed by
`twistedAction g` for `g` in a Krull neighbourhood of `1`. -/
theorem eventually_twistedAction_eq [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (f : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) :
    ∀ᶠ g in 𝓝 (1 : PadicAlgCl p ≃ₐ[L] PadicAlgCl p), twistedAction L ρ γ hγ u g f = f := by
  let jL : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := T)
  have hfin : ∀ᶠ g in comap jL (𝓝 1),
      ∀ i, f.val (ρ g (s i)) = twist (-u) (jL g).toRingEquiv * jL g • f.val (s i) :=
    eventually_all.mpr fun i ↦ (PadicComplex.mem_hodgeTateMaps.mp f.property) (s i)
  have hcont : Continuous jL :=
    AlgEquiv.continuous_restrictScalarsHom ℚ_[p] L (PadicAlgCl p)
  have ht : Tendsto (fun g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p ↦ g⁻¹) (𝓝 1) (comap jL (𝓝 1)) := by
    rw [tendsto_comap_iff]
    have h1 : jL ((1 : PadicAlgCl p ≃ₐ[L] PadicAlgCl p)⁻¹) = 1 := by simp
    exact h1 ▸ (hcont.comp continuous_inv).continuousAt.tendsto
  filter_upwards [ht.eventually hfin] with g hg
  ext x
  have hx : x ∈ Submodule.span R (Set.range s) := by rw [hs]; exact Submodule.mem_top
  refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ ?_)
    (fun r y _ hy ↦ ?_) hx
  · rintro _ ⟨i, rfl⟩
    rw [twistedAction_apply, hg i, map_inv]
    have hinv : twist (-u) (jL g)⁻¹.toRingEquiv = twist u (jL g).toRingEquiv := by
      have hre : (jL g)⁻¹.toRingEquiv = (jL g).toRingEquiv⁻¹ := rfl
      rw [hre, twist_inv, neg_neg]
    dsimp only [jL] at hinv ⊢
    rw [hinv, algEquiv_smul_mul, smul_twist, algEquiv_smul_inv_smul,
      ← mul_assoc, twist_neg_mul_twist, one_mul]
  · simp only [map_add] at hy hz ⊢
    rw [hy, hz]
  · simp only [map_smulₛₗ] at hy ⊢
    rw [hy]

/-- A Hodge–Tate map is fixed by all `twistedAction g` if and only if it lies in
`hodgeTateInvariants L ρ γ u`. -/
theorem forall_twistedAction_eq_iff
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (f : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) :
    (∀ g, twistedAction L ρ γ hγ u g f = f) ↔
      (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p])).symm f.val ∈
        hodgeTateInvariants L ρ γ u := by
  let jL : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  rw [mem_hodgeTateInvariants]
  simp only [AddEquiv.apply_symm_apply]
  constructor
  · intro hf g x
    have hinv := congrArg (fun k : hodgeTateMaps jL ρ γ u ↦ k.val x) (hf g⁻¹)
    rw [twistedAction_apply, inv_inv, map_inv] at hinv
    have htw : twist (-u) (jL g)⁻¹.toRingEquiv = twist u (jL g).toRingEquiv := by
      have hre : (jL g)⁻¹.toRingEquiv = (jL g).toRingEquiv⁻¹ := rfl
      rw [hre, twist_inv, neg_neg]
    dsimp only [jL] at htw hinv ⊢
    rw [htw] at hinv
    have hact := congrArg (fun y : ℂ_[p] ↦
      twist (-u) (AlgEquiv.restrictScalarsHom ℚ_[p] g).toRingEquiv *
        (AlgEquiv.restrictScalarsHom ℚ_[p] g) • y) hinv
    simp only [algEquiv_smul_mul, smul_twist, algEquiv_smul_inv_smul,
      ← mul_assoc, twist_neg_mul_twist, one_mul] at hact
    exact hact
  · intro hf g
    ext x
    rw [twistedAction_apply, hf g⁻¹ x, map_inv]
    have hinv : twist (-u) (jL g)⁻¹.toRingEquiv = twist u (jL g).toRingEquiv := by
      have hre : (jL g)⁻¹.toRingEquiv = (jL g).toRingEquiv⁻¹ := rfl
      rw [hre, twist_inv, neg_neg]
    dsimp only [jL] at hinv ⊢
    rw [hinv, algEquiv_smul_mul, smul_twist, algEquiv_smul_inv_smul,
      ← mul_assoc, twist_neg_mul_twist, one_mul]

/-- The canonical `PadicAlgCl p`-linear map from `PadicAlgCl p ⊗[L] hodgeTateInvariants L ρ γ u`
to `hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u` sending `a ⊗ₜ f` to `a • f`. -/
noncomputable def descentMap
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p]) (u : ℤ) :
    PadicAlgCl p ⊗[L] hodgeTateInvariants L ρ γ u →ₗ[PadicAlgCl p]
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u :=
  let V := hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u
  letI : Module L V := Module.compHom V (algebraMap L (PadicAlgCl p))
  haveI : IsScalarTower L (PadicAlgCl p) V :=
    ⟨fun c a v ↦ by
      rw [Algebra.smul_def, mul_smul]
      rfl⟩
  let incl : hodgeTateInvariants L ρ γ u →ₗ[L] V :=
    { toFun := fun f ↦
        ⟨RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f.val,
          hodgeTateInvariants.mem_hodgeTateMaps f.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  incl.liftBaseChange (PadicAlgCl p)

/-- Action of `descentMap` on a pure tensor `a ⊗ₜ f`. -/
@[simp]
theorem descentMap_tmul
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p]) (u : ℤ)
    (a : PadicAlgCl p) (f : hodgeTateInvariants L ρ γ u) :
    descentMap L ρ γ u (a ⊗ₜ[L] f) =
      a • ⟨RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f.val,
        hodgeTateInvariants.mem_hodgeTateMaps f.property⟩ := by
  ext x
  simp only [descentMap, LinearMap.liftBaseChange_tmul, SetLike.val_smul, LinearMap.smul_apply]
  rfl

/-- **Smooth semilinear Galois descent for Hodge–Tate maps.** When `PadicAlgCl p / L` is Galois,
`T` is finitely generated over `R`, and `Gal(PadicAlgCl p / L)` fixes `γ(R)` pointwise,
`descentMap L ρ γ u` is bijective. -/
theorem descentMap_bijective [IsGalois L (PadicAlgCl p)] [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) :
    Function.Bijective (descentMap L ρ γ u) := by
  let : AddCommGroup (hodgeTateInvariants L ρ γ u) := Submodule.addCommGroup _
  let : AddCommGroup (hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u) :=
    Submodule.addCommGroup _
  let incl : hodgeTateInvariants L ρ γ u →+
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u :=
    { toFun := fun f ↦
        ⟨RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f.val,
          hodgeTateInvariants.mem_hodgeTateMaps f.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  refine TauCeti.GaloisDescent.bijective_of_smooth_semilinear
    (twistedAction L ρ γ hγ u) (twistedAction_one L ρ γ hγ u)
    (twistedAction_mul L ρ γ hγ u) (eventually_twistedAction_eq L ρ γ hγ u)
    incl
    (fun f₁ f₂ h ↦ Subtype.ext <| (RestrictScalars.addEquiv L (PadicAlgCl p) _).injective
      (congrArg (fun k : hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u ↦ k.val) h))
    (fun _ _ ↦ rfl)
    (fun f ↦ (forall_twistedAction_eq_iff L ρ γ hγ u f).trans
      ⟨fun hf ↦ ⟨⟨_, hf⟩, Subtype.ext (AddEquiv.apply_symm_apply _ _)⟩,
       by
         rintro ⟨w, rfl⟩
         exact (AddEquiv.symm_apply_apply
           (RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p])) w.val).symm ▸ w.property⟩)
    (descentMap L ρ γ u) (descentMap_tmul L ρ γ u)

/-- **Galois descent equivalence for Hodge–Tate maps.** When `PadicAlgCl p / L` is Galois, `T` is
finitely generated over `R`, and `Gal(PadicAlgCl p / L)` fixes `γ(R)` pointwise, scalar extension
identifies `PadicAlgCl p ⊗[L] hodgeTateInvariants L ρ γ u` with
`hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u`. -/
noncomputable def descentEquiv [IsGalois L (PadicAlgCl p)] [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) :
    PadicAlgCl p ⊗[L] hodgeTateInvariants L ρ γ u ≃ₗ[PadicAlgCl p]
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u :=
  LinearEquiv.ofBijective (descentMap L ρ γ u) (descentMap_bijective L ρ γ hγ u)

/-- Action of `descentEquiv` on a pure tensor `a ⊗ₜ f`. -/
@[simp]
theorem descentEquiv_tmul [IsGalois L (PadicAlgCl p)] [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) (a : PadicAlgCl p) (f : hodgeTateInvariants L ρ γ u) :
    descentEquiv L ρ γ hγ u (a ⊗ₜ[L] f) =
      a • ⟨RestrictScalars.addEquiv L (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) f.val,
        hodgeTateInvariants.mem_hodgeTateMaps f.property⟩ :=
  descentMap_tmul L ρ γ u a f

end hodgeTateMaps

/-- **Hodge–Tate jumps equal invariant dimensions.** When `PadicAlgCl p / L` is Galois, `T` is
finitely generated over `R`, and `Gal(PadicAlgCl p / L)` fixes `γ(R)` pointwise, the Hodge–Tate
jump `hodgeTateJump (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u` equals the `L`-dimension of
`hodgeTateInvariants L ρ γ u`. -/
theorem hodgeTateJump_eq_finrank_hodgeTateInvariants [IsGalois L (PadicAlgCl p)]
    [Module.Finite R T]
    (ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T) (γ : R →+* ℂ_[p])
    (hγ : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (r : R),
      (AlgEquiv.restrictScalarsHom ℚ_[p] g) • γ r = γ r)
    (u : ℤ) :
    hodgeTateJump (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u =
      Module.finrank L (hodgeTateInvariants L ρ γ u) := by
  let : AddCommGroup (hodgeTateInvariants L ρ γ u) := Submodule.addCommGroup _
  have : Module.Free L (hodgeTateInvariants L ρ γ u) :=
    Module.Free.of_divisionRing L (hodgeTateInvariants L ρ γ u)
  rw [hodgeTateJump_def, ← (hodgeTateMaps.descentEquiv L ρ γ hγ u).finrank_eq,
    Module.finrank_baseChange]

end PadicComplex
