/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Transfer
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Extension
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic

/-!
# Unramified characters of the Weil group

Let `K` be a nonarchimedean local field with Weil group `W_K` and degree
`deg : W_K → ℤ` (`TauCeti.ClassFieldTheory.weilDegree`), normalized so that the arithmetic
Frobenius lifts have degree `1`. For every element `α` of a topological group `G` the
**unramified Weil character** `w ↦ α ^ deg w` is a continuous character of `W_K`
(`TauCeti.GaloisRep.weilUnramifiedCharacter`): unlike its Galois counterpart, it needs no
continuity condition on `n ↦ α ^ n`, because the degree map to the discrete group `ℤ` is
continuous for the Weil topology. It is trivial on inertia and sends every arithmetic Frobenius
lift to `α`, and it is the only homomorphism with these two properties
(`TauCeti.GaloisRep.eq_weilUnramifiedHom`). The underlying homomorphism
`TauCeti.GaloisRep.weilUnramifiedHom` is defined for a group `G` without a topology.

In the docstrings below, `λ(α)` is shorthand for `weilUnramifiedCharacter K α`.

## Main definitions

* `TauCeti.GaloisRep.weilUnramifiedHom K α`: the homomorphism `w ↦ α ^ deg w` to a group `G`.
* `TauCeti.GaloisRep.weilUnramifiedCharacter K α`: the continuous character `w ↦ α ^ deg w`.

## Main results

* `TauCeti.GaloisRep.weilUnramifiedHom_apply_of_mem_inertiaSubgroup`,
  `TauCeti.GaloisRep.weilUnramifiedHom_apply_of_isArithFrobeniusLift`,
  `TauCeti.GaloisRep.weilUnramifiedCharacter_apply_of_mem_inertiaSubgroup`,
  `TauCeti.GaloisRep.weilUnramifiedCharacter_apply_of_isArithFrobeniusLift`: trivial on
  inertia, `α` at Frobenius lifts.
* `TauCeti.GaloisRep.eq_weilUnramifiedHom`: uniqueness given the value at one Frobenius
  lift.
* `TauCeti.GaloisRep.coe_localCyclotomicCharacter_weilToAbsolute`: for a prime `ℓ` different from
  the residue characteristic, the `ℓ`-adic cyclotomic character is `w ↦ q ^ deg w` on `W_K`, where
  `q` is the cardinality of the residue field.
* `TauCeti.GaloisRep.weilUnramifiedHom_comp_weilTransfer`: the restriction to a finite separable
  extension of `K` of residue degree `f` is the homomorphism attached to `α ^ f`.
* `TauCeti.GaloisRep.exists_eq_weilUnramifiedCharacter_iff`: a continuous character of `W_K` is
  unramified exactly when it is trivial on inertia.
* `TauCeti.GaloisRep.weilUnramifiedHom_injective`,
  `TauCeti.GaloisRep.weilUnramifiedCharacter_injective`: `α ↦ λ(α)` is injective.
* `TauCeti.GaloisRep.weilUnramifiedCharacter_one`, `TauCeti.GaloisRep.weilUnramifiedCharacter_mul`,
  `TauCeti.GaloisRep.weilUnramifiedCharacter_inv`, `TauCeti.GaloisRep.weilUnramifiedCharacter_div`,
  `TauCeti.GaloisRep.comp_weilUnramifiedCharacter`,
  `TauCeti.GaloisRep.comp_weilUnramifiedHom`: `λ(1) = 1`, `λ(αβ) = λ(α) λ(β)`,
  `λ(α⁻¹) = λ(α)⁻¹`, `λ(α / β) = λ(α) / λ(β)` and coefficient change. The first four also hold for
  `weilUnramifiedHom`.
-/

public section

noncomputable section

open ValuativeRel TauCeti.ClassFieldTheory

namespace TauCeti

namespace GaloisRep

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {G : Type*} [Group G]

/-! ### The homomorphism to a group without a topology -/

/-- The homomorphism `w ↦ α ^ deg w` from the Weil group to a group `G`, for `α ∈ G`. It underlies
the unramified character `TauCeti.GaloisRep.weilUnramifiedCharacter`. -/
def weilUnramifiedHom (α : G) : WeilGroup K →* G :=
  (zpowersHom G α).comp (weilDegree K)

variable {K}

@[simp]
theorem weilUnramifiedHom_apply (α : G) (w : WeilGroup K) :
    weilUnramifiedHom K α w = α ^ (weilDegree K w).toAdd := by
  simp [weilUnramifiedHom]

/-- In terms of the geometric degree `deg`, the homomorphism attached to `α` is
`w ↦ α ^ (-deg w)`. -/
theorem weilUnramifiedHom_apply_eq_zpow_neg (α : G) (w : WeilGroup K) :
    weilUnramifiedHom K α w = α ^ (-(weilGeometricDegree K w).toAdd) := by
  simp

/-- The homomorphism `w ↦ α ^ deg w` is trivial on inertia. -/
theorem weilUnramifiedHom_apply_of_mem_inertiaSubgroup (α : G) {w : WeilGroup K}
    (hw : weilToAbsolute K w ∈ inertiaSubgroup K) : weilUnramifiedHom K α w = 1 := by
  have : weilDegree K w = 1 :=
    MonoidHom.mem_ker.1 ((ker_weilDegree K).ge (Subgroup.mem_comap.2 hw))
  simp [this]

/-- The homomorphism `w ↦ α ^ deg w` sends every arithmetic Frobenius lift to `α`. -/
theorem weilUnramifiedHom_apply_of_isArithFrobeniusLift (α : G) {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w)) : weilUnramifiedHom K α w = α := by
  simp [weilDegree_eq_ofAdd_one_iff.2 hw]

/-- **Uniqueness**: a homomorphism `W_K → G` trivial on inertia that sends one arithmetic Frobenius
lift to `α` is `w ↦ α ^ deg w`. -/
theorem eq_weilUnramifiedHom (α : G) (χ : WeilGroup K →* G)
    (hχ : ∀ w, weilToAbsolute K w ∈ inertiaSubgroup K → χ w = 1) {w₀ : WeilGroup K}
    (hw₀ : IsArithFrobeniusLift K (weilToAbsolute K w₀)) (hχw₀ : χ w₀ = α) :
    χ = weilUnramifiedHom K α := by
  refine weilGroup_monoidHom_ext hw₀ (MonoidHom.ext fun σ ↦ ?_) ?_
  · have h : weilToAbsolute K (inertiaToWeil K σ) ∈ inertiaSubgroup K := by
      rw [weilToAbsolute_inertiaToWeil]
      exact σ.property
    simp only [MonoidHom.comp_apply, hχ _ h,
      weilUnramifiedHom_apply_of_mem_inertiaSubgroup α h]
  · simp only [hχw₀, weilUnramifiedHom_apply_of_isArithFrobeniusLift α hw₀]

/-- **The cyclotomic character on the Weil group**: `χ(w) = q ^ deg w` in `ℚ_ℓ`, for `ℓ` different
from the residue characteristic and `q` the cardinality of the residue field. -/
theorem coe_localCyclotomicCharacter_weilToAbsolute {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : ℓ.Coprime (ringChar 𝓀[K])) (w : WeilGroup K) :
    ((localCyclotomicCharacter ℓ K (weilToAbsolute K w) : ℤ_[ℓ]) : ℚ_[ℓ]) =
      (Nat.card 𝓀[K] : ℚ_[ℓ]) ^ (weilDegree K w).toAdd := by
  obtain ⟨Φ, hΦ⟩ := exists_isArithFrobeniusLift_weilToAbsolute K
  -- `χ` is trivial on inertia, so it is `w ↦ q ^ deg w` for its value `χ(Φ) = q` at `Φ`.
  have h := DFunLike.congr_fun (eq_weilUnramifiedHom _
    ((localCyclotomicCharacter ℓ K : _ →* ℤ_[ℓ]ˣ).comp (weilToAbsolute K))
    (fun _ hw ↦ localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hℓ hw) hΦ rfl) w
  have h' := congrArg (Units.map (PadicInt.Coe.ringHom (p := ℓ) : ℤ_[ℓ] →* ℚ_[ℓ])) h
  simpa [map_zpow, Units.val_zpow_eq_zpow_val, Units.ext_iff,
    -localCyclotomicCharacter_apply, hΦ.coe_localCyclotomicCharacter ℓ hℓ] using h'

/-- **Coefficient change**: composing `w ↦ α ^ deg w` with a homomorphism `f` gives
`w ↦ f α ^ deg w`. -/
@[simp]
theorem comp_weilUnramifiedHom {H : Type*} [Group H] (f : G →* H) (α : G) :
    f.comp (weilUnramifiedHom K α) = weilUnramifiedHom K (f α) := by
  ext w
  simp

/-- **Restriction to a finite separable extension**: the homomorphism attached to `α` restricts
along an embedding of `L` into the separable closure of `K` to the one attached to `α ^ f`, where
`f` is the residue degree of `L/K`. -/
@[simp]
theorem weilUnramifiedHom_comp_weilTransfer {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (ι : L →ₐ[K] SeparableClosure K) (α : G) :
    (weilUnramifiedHom K α).comp (weilTransfer K L ι) =
      weilUnramifiedHom L (α ^ inertiaDegree K L) := by
  ext w
  simp [zpow_mul]

variable (K) in
/-- The homomorphism `w ↦ α ^ deg w` determines `α`, which is its value at a Frobenius lift. -/
theorem weilUnramifiedHom_injective :
    Function.Injective (weilUnramifiedHom K : G → WeilGroup K →* G) := by
  intro α β h
  obtain ⟨w₀, hw₀⟩ := exists_isArithFrobeniusLift_weilToAbsolute K
  rw [← weilUnramifiedHom_apply_of_isArithFrobeniusLift α hw₀,
    ← weilUnramifiedHom_apply_of_isArithFrobeniusLift β hw₀, h]

variable (K) in
/-- The homomorphism attached to `1` is trivial. -/
@[simp]
theorem weilUnramifiedHom_one : weilUnramifiedHom K (1 : G) = 1 := by
  ext w
  simp

/-- In a commutative group, `w ↦ α ^ deg w` is multiplicative in `α`. -/
@[simp]
theorem weilUnramifiedHom_mul {A : Type*} [CommGroup A] (α β : A) :
    weilUnramifiedHom K (α * β) = weilUnramifiedHom K α * weilUnramifiedHom K β := by
  ext w
  simp [mul_zpow]

/-- In a commutative group, the homomorphism attached to `α⁻¹` is the inverse of the one attached to
`α`. -/
@[simp]
theorem weilUnramifiedHom_inv {A : Type*} [CommGroup A] (α : A) :
    weilUnramifiedHom K α⁻¹ = (weilUnramifiedHom K α)⁻¹ := by
  ext w
  simp

/-- In a commutative group, the homomorphism attached to `α / β` is the quotient of the ones
attached to `α` and `β`. -/
@[simp]
theorem weilUnramifiedHom_div {A : Type*} [CommGroup A] (α β : A) :
    weilUnramifiedHom K (α / β) = weilUnramifiedHom K α / weilUnramifiedHom K β := by
  simp [div_eq_mul_inv]

/-! ### The continuous character -/

variable [TopologicalSpace G]

variable (K) in
/-- **The unramified character of the Weil group** attached to `α ∈ G`: `w ↦ α ^ deg w`. It is
continuous for the Weil topology, since the degree is continuous into the discrete group `ℤ`. -/
def weilUnramifiedCharacter (α : G) : WeilGroup K →ₜ* G where
  toMonoidHom := weilUnramifiedHom K α
  continuous_toFun :=
    (continuous_of_discreteTopology (f := zpowersHom G α)).comp (continuous_weilDegree K)

/-- The homomorphism that underlies the unramified Weil character. -/
@[simp]
theorem coe_weilUnramifiedCharacter (α : G) :
    (weilUnramifiedCharacter K α : WeilGroup K →* G) = weilUnramifiedHom K α :=
  (rfl)

@[simp]
theorem weilUnramifiedCharacter_apply (α : G) (w : WeilGroup K) :
    weilUnramifiedCharacter K α w = α ^ (weilDegree K w).toAdd :=
  weilUnramifiedHom_apply α w

/-- The unramified Weil character is trivial on inertia. -/
theorem weilUnramifiedCharacter_apply_of_mem_inertiaSubgroup (α : G) {w : WeilGroup K}
    (hw : weilToAbsolute K w ∈ inertiaSubgroup K) : weilUnramifiedCharacter K α w = 1 :=
  weilUnramifiedHom_apply_of_mem_inertiaSubgroup α hw

/-- The unramified Weil character sends every arithmetic Frobenius lift to `α`. -/
theorem weilUnramifiedCharacter_apply_of_isArithFrobeniusLift (α : G) {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w)) : weilUnramifiedCharacter K α w = α :=
  weilUnramifiedHom_apply_of_isArithFrobeniusLift α hw

/-- A continuous character of `W_K` is unramified, that is of the form `λ(α)`, exactly when it is
trivial on inertia. -/
theorem exists_eq_weilUnramifiedCharacter_iff {δ : WeilGroup K →ₜ* G} :
    (∃ α : G, δ = weilUnramifiedCharacter K α) ↔
      ∀ w, weilToAbsolute K w ∈ inertiaSubgroup K → δ w = 1 := by
  refine ⟨?_, fun hδ ↦ ?_⟩
  · rintro ⟨α, rfl⟩ w hw
    exact weilUnramifiedCharacter_apply_of_mem_inertiaSubgroup α hw
  · obtain ⟨w₀, hw₀⟩ := exists_isArithFrobeniusLift_weilToAbsolute K
    exact ⟨δ w₀, ContinuousMonoidHom.toMonoidHom_injective <|
      (eq_weilUnramifiedHom _ δ.toMonoidHom hδ hw₀ rfl).trans
        (coe_weilUnramifiedCharacter _).symm⟩

variable (K) in
/-- An unramified Weil character determines its value at a Frobenius lift, so `α ↦ λ(α)` is
injective. -/
theorem weilUnramifiedCharacter_injective :
    Function.Injective (weilUnramifiedCharacter K : G → WeilGroup K →ₜ* G) := by
  intro α β h
  refine weilUnramifiedHom_injective K ?_
  rw [← coe_weilUnramifiedCharacter, h, coe_weilUnramifiedCharacter]

variable (K) in
/-- `λ(1) = 1`: the unramified Weil character of `1` is trivial. -/
@[simp]
theorem weilUnramifiedCharacter_one : weilUnramifiedCharacter K (1 : G) = 1 := by
  ext w
  simp

/-- `λ(αβ) = λ(α) λ(β)`: the unramified Weil character `weilUnramifiedCharacter K` is
multiplicative in `α` in a commutative group. -/
@[simp]
theorem weilUnramifiedCharacter_mul {A : Type*} [CommGroup A] [TopologicalSpace A]
    [ContinuousMul A] (α β : A) :
    weilUnramifiedCharacter K (α * β) =
      weilUnramifiedCharacter K α * weilUnramifiedCharacter K β := by
  ext w
  simp [mul_zpow]

/-- `λ(α⁻¹) = λ(α)⁻¹` in a commutative topological group. -/
@[simp]
theorem weilUnramifiedCharacter_inv {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] (α : A) :
    weilUnramifiedCharacter K α⁻¹ = (weilUnramifiedCharacter K α)⁻¹ := by
  ext w
  simp

/-- `λ(α / β) = λ(α) / λ(β)` in a commutative topological group. -/
@[simp]
theorem weilUnramifiedCharacter_div {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] (α β : A) :
    weilUnramifiedCharacter K (α / β) =
      weilUnramifiedCharacter K α / weilUnramifiedCharacter K β := by
  simp [div_eq_mul_inv]

/-- **Coefficient change**: composing with a continuous homomorphism `f` gives the unramified Weil
character of `f α`. -/
@[simp]
theorem comp_weilUnramifiedCharacter {H : Type*} [Group H] [TopologicalSpace H] (f : G →ₜ* H)
    (α : G) : f.comp (weilUnramifiedCharacter K α) = weilUnramifiedCharacter K (f α) := by
  ext w
  simp

end GaloisRep

end TauCeti
