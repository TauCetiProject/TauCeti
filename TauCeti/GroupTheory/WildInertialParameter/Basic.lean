/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting

/-!
# Wild inertial parameters

Let `π : L →* W` be a homomorphism of groups, thought of as the projection of an L-group
`L = G^∨ ⋊ W` onto the Weil group `W`, and let `i : P →* W` be a homomorphism, thought of as the
inclusion of wild inertia. A **wild inertial parameter** is a homomorphism `ρ : P →* L` which is
the restriction `φ ∘ i` of some section `φ : W →* L` of `π`. The section is a condition, not part of
the data: two wild inertial parameters with the same underlying homomorphism are equal, however
they were extended. In particular `π ∘ ρ = i`, so when `i` is injective and `P` is nontrivial the
trivial homomorphism is never a wild inertial parameter.

The kernel of `π` (the dual group `G^∨`) acts on wild inertial parameters by conjugation, and
restriction of sections to `P` is compatible with this action. Only the kernel acts: conjugating
by an element `x` with `π x ≠ 1` changes `π ∘ ρ` to the conjugate of `i` by `π x`.

For a semidirect product `L = H ⋊[α] W` with its projection, a wild inertial parameter is the same
as its first coordinate, a crossed cocycle for `α ∘ i`, and the crossed cocycles which arise are
exactly the restrictions along `i` of crossed cocycles on `W`. Conjugation by `inl h` becomes
gauge by `h`, so the conjugation action above is the gauge action of
`TauCeti.CrossedCocycle`.

This is the group-theoretic part of the notion of Kurinczuk, Skodlerack and Stevens. For a
quasi-split classical group they require in addition that the section be an admissible Langlands
parameter of the Weil group; that condition needs the topology and the `SL₂` factor of the Weil–
Deligne group and is not imposed here.

## Main definitions

* `TauCeti.WildInertialParameter π i`: the wild inertial parameters for `π : L →* W` and
  `i : P →* W`.
* `TauCeti.WildInertialParameter.ofSection`: the restriction `φ ∘ i` of a section `φ` of `π`.
* `TauCeti.WildInertialParameter.instMulAction`: the conjugation action of the kernel of `π`.
* `TauCeti.WildInertialParameter.toCrossedCocycle`: for `L = H ⋊[α] W`, the first coordinate of a
  wild inertial parameter, a crossed cocycle for `α ∘ i`.

## Main results

* `TauCeti.WildInertialParameter.comp_toMonoidHom`: a wild inertial parameter lifts `i`.
* `TauCeti.WildInertialParameter.toMonoidHom_eq_one_iff`: a wild inertial parameter is the trivial
  homomorphism exactly when `i` is; in particular (`toMonoidHom_ne_one`) it is not when `i` is
  injective and `P` is nontrivial.
* `TauCeti.WildInertialParameter.ofSection_smul`: restriction of sections commutes with
  conjugation by the kernel of `π`.
* `TauCeti.WildInertialParameter.toCrossedCocycle_inl_smul`: conjugation by `inl h` is gauge by
  `h`.
* `TauCeti.WildInertialParameter.range_toCrossedCocycle`: the first coordinates of wild inertial
  parameters are the restrictions along `i` of crossed cocycles on `W`.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §§1.20–1.21.
-/

public section

namespace MonoidHom

variable {L W : Type*} [Group L] [Group W]

/-- Conjugating a section of `π` by an element of the kernel of `π` gives a section of `π`. -/
theorem comp_conj_comp_eq_id_of_mem_ker {π : L →* W} {φ : W →* L}
    (hφ : π.comp φ = MonoidHom.id W) {x : L} (hx : x ∈ π.ker) :
    π.comp ((MulAut.conj x).toMonoidHom.comp φ) = MonoidHom.id W :=
  MonoidHom.ext fun w ↦ by
    simpa [MonoidHom.mem_ker.mp hx] using DFunLike.congr_fun hφ w

end MonoidHom

namespace TauCeti

open SemidirectProduct

variable {L W P : Type*} [Group L] [Group W] [Group P]

/-- A **wild inertial parameter** for a projection `π : L →* W` and a homomorphism `i : P →* W`: a
homomorphism `ρ : P →* L` of the form `φ ∘ i` for some section `φ : W →* L` of `π`. The section is
only required to exist; it is not part of the data. -/
structure WildInertialParameter (π : L →* W) (i : P →* W) where
  /-- The underlying homomorphism of a wild inertial parameter. -/
  toMonoidHom : P →* L
  /-- The parameter extends to a section of `π`. -/
  exists_section : ∃ φ : W →* L, π.comp φ = MonoidHom.id W ∧ φ.comp i = toMonoidHom

namespace WildInertialParameter

variable {π : L →* W} {i : P →* W}

instance : FunLike (WildInertialParameter π i) P L where
  coe ρ := ρ.toMonoidHom
  coe_injective ρ ρ' h := by
    cases ρ
    cases ρ'
    congr
    exact DFunLike.coe_injective h

instance : MonoidHomClass (WildInertialParameter π i) P L where
  map_mul ρ := ρ.toMonoidHom.map_mul
  map_one ρ := ρ.toMonoidHom.map_one

/-- A wild inertial parameter is determined by its underlying homomorphism. -/
@[ext]
theorem ext {ρ ρ' : WildInertialParameter π i} (h : ∀ p, ρ p = ρ' p) : ρ = ρ' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toMonoidHom (ρ : WildInertialParameter π i) : ⇑ρ.toMonoidHom = ρ :=
  (rfl)

@[simp]
theorem coe_mk (ρ : P →* L)
    (hρ : ∃ φ : W →* L, π.comp φ = MonoidHom.id W ∧ φ.comp i = ρ) :
    ⇑(⟨ρ, hρ⟩ : WildInertialParameter π i) = ρ :=
  (rfl)

theorem toMonoidHom_injective :
    Function.Injective (toMonoidHom : WildInertialParameter π i → P →* L) :=
  fun _ _ h ↦ ext fun p ↦ DFunLike.congr_fun h p

@[simp]
theorem toMonoidHom_inj {ρ ρ' : WildInertialParameter π i} :
    ρ.toMonoidHom = ρ'.toMonoidHom ↔ ρ = ρ' :=
  toMonoidHom_injective.eq_iff

/-- A wild inertial parameter lifts `i` along `π`. -/
@[simp]
theorem comp_toMonoidHom (ρ : WildInertialParameter π i) : π.comp ρ.toMonoidHom = i := by
  obtain ⟨φ, hφ, hρ⟩ := ρ.exists_section
  rw [← hρ, ← MonoidHom.comp_assoc, hφ, MonoidHom.id_comp]

@[simp]
theorem comp_toMonoidHom_apply (ρ : WildInertialParameter π i) (p : P) : π (ρ p) = i p :=
  DFunLike.congr_fun ρ.comp_toMonoidHom p

/-- A wild inertial parameter is the trivial homomorphism exactly when `i` is. -/
theorem toMonoidHom_eq_one_iff (ρ : WildInertialParameter π i) : ρ.toMonoidHom = 1 ↔ i = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ρ.comp_toMonoidHom, h, MonoidHom.comp_one]
  · obtain ⟨φ, -, hρ⟩ := ρ.exists_section
    rw [← hρ, h, MonoidHom.comp_one]

/-- When `i` is injective and `P` is nontrivial, a wild inertial parameter is not the trivial
homomorphism. -/
theorem toMonoidHom_ne_one [Nontrivial P] (hi : Function.Injective i)
    (ρ : WildInertialParameter π i) : ρ.toMonoidHom ≠ 1 :=
  ρ.toMonoidHom_eq_one_iff.not.mpr fun h ↦ hi.ne (exists_ne (1 : P)).choose_spec <| by
    simp [h]

/-! ### Restriction of sections -/

/-- The wild inertial parameter `φ ∘ i` obtained by restricting a section `φ` of `π`. -/
def ofSection (φ : W →* L) (hφ : π.comp φ = MonoidHom.id W) : WildInertialParameter π i :=
  ⟨φ.comp i, φ, hφ, rfl⟩

@[simp]
theorem ofSection_apply (φ : W →* L) (hφ : π.comp φ = MonoidHom.id W) (p : P) :
    ofSection (i := i) φ hφ p = φ (i p) :=
  (rfl)

@[simp]
theorem toMonoidHom_ofSection (φ : W →* L) (hφ : π.comp φ = MonoidHom.id W) :
    (ofSection (i := i) φ hφ).toMonoidHom = φ.comp i :=
  (rfl)

/-- Every wild inertial parameter is the restriction of a section of `π`. -/
theorem exists_eq_ofSection (ρ : WildInertialParameter π i) :
    ∃ (φ : W →* L) (hφ : π.comp φ = MonoidHom.id W), ofSection φ hφ = ρ := by
  obtain ⟨φ, hφ, hρ⟩ := ρ.exists_section
  exact ⟨φ, hφ, toMonoidHom_injective hρ⟩

/-! ### Conjugation by the kernel of the projection -/

/-- Conjugation by `x` in the kernel of `π` sends a wild inertial parameter `ρ` to
`p ↦ x * ρ p * x⁻¹`. -/
instance : SMul π.ker (WildInertialParameter π i) where
  smul x ρ := ⟨(MulAut.conj (x : L)).toMonoidHom.comp ρ.toMonoidHom, by
    obtain ⟨φ, hφ, hρ⟩ := ρ.exists_section
    exact ⟨_, MonoidHom.comp_conj_comp_eq_id_of_mem_ker hφ x.property,
      by rw [MonoidHom.comp_assoc, hρ]⟩⟩

@[simp]
theorem smul_apply (x : π.ker) (ρ : WildInertialParameter π i) (p : P) :
    (x • ρ) p = x * ρ p * (x : L)⁻¹ :=
  (rfl)

@[simp]
theorem toMonoidHom_smul (x : π.ker) (ρ : WildInertialParameter π i) :
    (x • ρ).toMonoidHom = (MulAut.conj (x : L)).toMonoidHom.comp ρ.toMonoidHom :=
  (rfl)

/-- The kernel of `π` acts on wild inertial parameters by conjugation. -/
instance instMulAction : MulAction π.ker (WildInertialParameter π i) where
  one_smul ρ := ext fun p ↦ by simp
  mul_smul x y ρ := ext fun p ↦ by simp [mul_assoc]

/-- Restriction of sections to `P` commutes with conjugation by the kernel of `π`. -/
theorem ofSection_smul (x : π.ker) (φ : W →* L) (hφ : π.comp φ = MonoidHom.id W) :
    x • ofSection (i := i) φ hφ =
      ofSection ((MulAut.conj (x : L)).toMonoidHom.comp φ)
        (MonoidHom.comp_conj_comp_eq_id_of_mem_ker hφ x.property) :=
  (rfl)

/-! ### Semidirect products -/

section SemidirectProduct

variable {H : Type*} [Group H] {α : W →* MulAut H}

/-- For `L = H ⋊[α] W`, the first coordinate `p ↦ (ρ p).left` of a wild inertial parameter, a
crossed cocycle for `α ∘ i`. -/
def toCrossedCocycle (ρ : WildInertialParameter (rightHom : H ⋊[α] W →* W) i) :
    CrossedCocycle (α.comp i) :=
  CrossedCocycle.ofSemidirectHom ρ.toMonoidHom ρ.comp_toMonoidHom

@[simp]
theorem toCrossedCocycle_apply (ρ : WildInertialParameter (rightHom : H ⋊[α] W →* W) i) (p : P) :
    ρ.toCrossedCocycle p = (ρ p).left :=
  CrossedCocycle.ofSemidirectHom_apply _ _ p

/-- For `L = H ⋊[α] W`, the second coordinate of a wild inertial parameter is `i`. -/
@[simp]
theorem right_apply (ρ : WildInertialParameter (rightHom : H ⋊[α] W →* W) i) (p : P) :
    (ρ p).right = i p :=
  ρ.comp_toMonoidHom_apply p

/-- The lift of `i` attached to the first coordinate of a wild inertial parameter is the
parameter itself. -/
@[simp]
theorem toSemidirectHom_toCrossedCocycle
    (ρ : WildInertialParameter (rightHom : H ⋊[α] W →* W) i) :
    ρ.toCrossedCocycle.toSemidirectHom = ρ.toMonoidHom :=
  MonoidHom.ext fun p ↦ by ext <;> simp

/-- A wild inertial parameter of a semidirect product is determined by its first coordinate. -/
theorem toCrossedCocycle_injective :
    Function.Injective
      (toCrossedCocycle : WildInertialParameter (rightHom : H ⋊[α] W →* W) i → _) :=
  fun ρ ρ' h ↦ toMonoidHom_injective <| by
    rw [← toSemidirectHom_toCrossedCocycle, h, toSemidirectHom_toCrossedCocycle]

@[simp]
theorem toCrossedCocycle_inj {ρ ρ' : WildInertialParameter (rightHom : H ⋊[α] W →* W) i} :
    ρ.toCrossedCocycle = ρ'.toCrossedCocycle ↔ ρ = ρ' :=
  toCrossedCocycle_injective.eq_iff

/-- Restricting the splitting `w ↦ (c w, w)` of a crossed cocycle `c` on `W` gives a wild
inertial parameter whose first coordinate is the restriction of `c` along `i`. -/
@[simp]
theorem toCrossedCocycle_ofSection_toSplitting (c : CrossedCocycle α) :
    (ofSection (π := rightHom) (i := i) c.toSplitting.toMonoidHom
      (MonoidHom.ext c.toSplitting.rightHom_splitting)).toCrossedCocycle = c.comap i :=
  CrossedCocycle.ext fun _ ↦ by simp

/-- The first coordinates of the wild inertial parameters of `H ⋊[α] W` are exactly the
restrictions along `i` of the crossed cocycles of `W` for `α`. -/
theorem range_toCrossedCocycle :
    Set.range (toCrossedCocycle : WildInertialParameter (rightHom : H ⋊[α] W →* W) i → _) =
      Set.range fun c : CrossedCocycle α ↦ c.comap i := by
  ext d
  constructor
  · rintro ⟨ρ, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := ρ.exists_eq_ofSection
    let s : (toGroupExtension α).Splitting := ⟨φ, fun w ↦ DFunLike.congr_fun hφ w⟩
    refine ⟨s.toCrossedCocycle, ?_⟩
    dsimp only
    rw [← toCrossedCocycle_ofSection_toSplitting, CrossedCocycle.toSplitting_toCrossedCocycle]
  · rintro ⟨c, rfl⟩
    exact ⟨_, toCrossedCocycle_ofSection_toSplitting c⟩

/-- Conjugation by `SemidirectProduct.inl h` acts on first coordinates as gauge by `h`:
`p ↦ h * (ρ p).left * (α (i p) h)⁻¹`. -/
@[simp]
theorem toCrossedCocycle_inl_smul (h : H)
    (ρ : WildInertialParameter (rightHom : H ⋊[α] W →* W) i) :
    ((⟨inl h, MonoidHom.mem_ker.mpr (rightHom_inl h)⟩ : (rightHom : H ⋊[α] W →* W).ker) •
      ρ).toCrossedCocycle = h • ρ.toCrossedCocycle :=
  CrossedCocycle.ext fun p ↦ by simp [mul_assoc]

end SemidirectProduct

end WildInertialParameter

end TauCeti
