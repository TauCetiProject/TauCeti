/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import TauCeti.Algebra.Module.Submodule.Saturation

/-!
# Functional cutouts and functoriality of equivariant form submodules

Constructs and establishes functoriality of submodules cut out by families of linear functionals:
`LinearMap.equivariantFunctionals`, `Submodule.functionalOrbitCutout`, and
`Submodule.functionalRestriction`, together with span, saturation, and semilinear `comap` transport.

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/Modules.lean` (`forms`, `kisinAinf`, `valueFieldPoints`,
`frobKisinAinf`, `wittMap_mem_ainfLattice`, `Hom.comp_wittMap_mem_forms`,
`Hom.wittMap_mem_kisinAinf`, `Hom.wittMap_mem_kisinModule`, and `Hom.wittMap_mem_frobKisinAinf`).
-/

public section

namespace LinearMap

variable {R X X' Y L L' G : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid X'] [Module R X'] [AddCommMonoid Y] [Module R Y]

/-- `R`-linear functionals `X →ₗ[R] Y` that are `G`-equivariant on the image of `ι : L → X`. -/
def equivariantFunctionals [SMul G L] [SMul G Y] (ι : L → X) : Set (X →ₗ[R] Y) :=
  {μ | ∀ (t : L) (g : G), μ (ι (g • t)) = g • μ (ι t)}
@[simp]
theorem mem_equivariantFunctionals [SMul G L] [SMul G Y] {ι : L → X} {μ : X →ₗ[R] Y} :
    μ ∈ equivariantFunctionals (R := R) (Y := Y) (G := G) ι ↔
      ∀ (t : L) (g : G), μ (ι (g • t)) = g • μ (ι t) := Iff.rfl

/-- Pullback of a `G`-equivariant functional along an intertwining linear map. -/
theorem comp_mem_equivariantFunctionals [SMul G L] [SMul G L'] [SMul G Y]
    {ι : L → X} {ι' : L' → X'} {F : L → L'} (hF : ∀ (g : G) (t : L), F (g • t) = g • F t)
    {f : X →ₗ[R] X'} (hf : ∀ t : L, f (ι t) = ι' (F t)) {μ : X' →ₗ[R] Y}
    (hμ : μ ∈ equivariantFunctionals (R := R) (Y := Y) (G := G) ι') :
    μ.comp f ∈ equivariantFunctionals (R := R) (Y := Y) (G := G) ι := fun t g ↦ by
  simp only [LinearMap.comp_apply, hf, hF]; exact hμ (F t) g

/-- Pullback of a `G`-equivariant functional of a given type along an intertwining linear map. -/
theorem comp_mem_equivariantFunctionals_of_type [SMul G L] [SMul G L'] [SMul G Y]
    {ι : L → X} {ι' : L' → X'} {F : L → L'} (hF : ∀ (g : G) (t : L), F (g • t) = g • F t)
    {f : X →ₗ[R] X'} (hf : ∀ t : L, f (ι t) = ι' (F t))
    {e : X → X} {e' : X' → X'} (he : ∀ x : X, f (e x) = e' (f x)) {W : Set Y}
    {μ : X' →ₗ[R] Y} (hμ : μ ∈ equivariantFunctionals (R := R) (Y := Y) (G := G) ι')
    (hW : ∀ t' : L', μ (e' (ι' t')) ∈ W) :
    μ.comp f ∈ equivariantFunctionals (R := R) (Y := Y) (G := G) ι ∧
      ∀ t : L, (μ.comp f) (e (ι t)) ∈ W :=
  ⟨comp_mem_equivariantFunctionals hF hf hμ, fun t ↦ by
    simp only [LinearMap.comp_apply, he, hf]; exact hW (F t)⟩

end LinearMap

namespace Submodule

section FunctionalOrbitCutout

variable {R X X' Y : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid X'] [Module R X'] [AddCommMonoid Y] [Module R Y]

/-- An intertwining linear map `f` sends `span R (range ι)` into `span R (range ι')`. -/
theorem map_span_range_le_of_intertwine {L L' : Type*} {ι : L → X} {ι' : L' → X'} {F : L → L'}
    {f : X →ₗ[R] X'} (hf : ∀ t : L, f (ι t) = ι' (F t)) :
    (Submodule.span R (Set.range ι)).map f ≤ Submodule.span R (Set.range ι') := by
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨F t, (hf t).symm⟩

/-- The `R`-submodule of `x : X` with `μ (ψ i x) ∈ W i` for all `i` and `μ ∈ Φ`. -/
def functionalOrbitCutout {ι : Sort*} {σ : ι → R →+* R} (ψ : (i : ι) → X →ₛₗ[σ i] X)
    (Φ : Set (X →ₗ[R] Y)) (W : ι → Submodule R Y) : Submodule R X where
  carrier := {x : X | ∀ i, ∀ μ ∈ Φ, μ (ψ i x) ∈ W i}
  zero_mem' := fun i μ _ ↦ by simp
  add_mem' hx hy i μ hμ := by rw [map_add, map_add]; exact (W i).add_mem (hx i μ hμ) (hy i μ hμ)
  smul_mem' r x hx i μ hμ := by
    rw [map_smulₛₗ, map_smul]; exact (W i).smul_mem (σ i r) (hx i μ hμ)
@[simp]
theorem mem_functionalOrbitCutout {ι : Sort*} {σ : ι → R →+* R} {ψ : (i : ι) → X →ₛₗ[σ i] X}
    {Φ : Set (X →ₗ[R] Y)} {W : ι → Submodule R Y} {x : X} :
    x ∈ functionalOrbitCutout ψ Φ W ↔ ∀ i, ∀ μ ∈ Φ, μ (ψ i x) ∈ W i := Iff.rfl

/-- `functionalOrbitCutout ψ Φ W` is the intersection of `(W i).comap (μ ∘ ψ i)`. -/
theorem functionalOrbitCutout_eq_iInf {ι : Sort*} {σ : ι → R →+* R} (ψ : (i : ι) → X →ₛₗ[σ i] X)
    (Φ : Set (X →ₗ[R] Y)) (W : ι → Submodule R Y) :
    functionalOrbitCutout ψ Φ W = ⨅ (i : ι) (μ ∈ Φ), (W i).comap (μ.comp (ψ i)) := by ext x; simp

/-- `comap` of `functionalOrbitCutout` along `η` composes the orbit family `ψ` with `η`. -/
theorem functionalOrbitCutout_comap {ι : Sort*} {σ σ' : ι → R →+* R} {τ : R →+* R}
    [∀ i, RingHomCompTriple τ (σ i) (σ' i)] (ψ : (i : ι) → X →ₛₗ[σ i] X) (Φ : Set (X →ₗ[R] Y))
    (W : ι → Submodule R Y) (η : X →ₛₗ[τ] X) :
    (functionalOrbitCutout ψ Φ W).comap η =
      functionalOrbitCutout (σ := σ') (fun i ↦ (ψ i).comp η) Φ W := by ext x; simp

/-- Functoriality of `functionalOrbitCutout` along an intertwining linear map. -/
theorem map_functionalOrbitCutout_le {ι : Sort*} {σ : ι → R →+* R} {ψ : (i : ι) → X →ₛₗ[σ i] X}
    {ψ' : (i : ι) → X' →ₛₗ[σ i] X'} {Φ : Set (X →ₗ[R] Y)} {Φ' : Set (X' →ₗ[R] Y)}
    {W : ι → Submodule R Y} {f : X →ₗ[R] X'} (hψ : ∀ i x, f (ψ i x) = ψ' i (f x))
    (hΦ : ∀ μ ∈ Φ', μ.comp f ∈ Φ) :
    (functionalOrbitCutout ψ Φ W).map f ≤ functionalOrbitCutout ψ' Φ' W := by
  rintro _ ⟨x, hx, rfl⟩ i μ hμ
  rw [← hψ]; exact hx i (μ.comp f) (hΦ μ hμ)

/-- Functoriality of `Submodule.comap` along intertwined semilinear endomorphisms `η` and `η'`. -/
theorem map_comap_le_comap_of_intertwine {τ : R →+* R} {Q : Submodule R X} {Q' : Submodule R X'}
    {η : X →ₛₗ[τ] X} {η' : X' →ₛₗ[τ] X'} {f : X →ₗ[R] X'} (hQ : Q.map f ≤ Q')
    (hη : ∀ x, f (η x) = η' (f x)) : (Q.comap η).map f ≤ Q'.comap η' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_comap, ← hη]; exact hQ ⟨η x, hx, rfl⟩

end FunctionalOrbitCutout

section SaturationCutout

variable {R X X' Y : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid X'] [Module R X'] [AddCommMonoid Y] [Module R Y]

/-- Combined functoriality of `Submodule.saturation M P ⊓ functionalOrbitCutout ψ Φ W`. -/
theorem map_saturation_inf_functionalOrbitCutout_le {ι : Sort*} {σ : ι → R →+* R}
    (M : Submonoid R) {P : Submodule R X} {P' : Submodule R X'}
    {ψ : (i : ι) → X →ₛₗ[σ i] X} {ψ' : (i : ι) → X' →ₛₗ[σ i] X'}
    {Φ : Set (X →ₗ[R] Y)} {Φ' : Set (X' →ₗ[R] Y)} {W : ι → Submodule R Y}
    {f : X →ₗ[R] X'} (hP : P.map f ≤ P') (hψ : ∀ i x, f (ψ i x) = ψ' i (f x))
    (hΦ : ∀ μ ∈ Φ', μ.comp f ∈ Φ) :
    (Submodule.saturation M P ⊓ functionalOrbitCutout ψ Φ W).map f ≤
      Submodule.saturation M P' ⊓ functionalOrbitCutout ψ' Φ' W := by
  rintro _ ⟨x, ⟨hx_sat, hx_cut⟩, rfl⟩
  exact ⟨Submodule.map_mem_saturation_of_dvd f (fun y hy ↦ hP ⟨y, hy, rfl⟩)
    (fun r hr ↦ ⟨r, hr, dvd_rfl⟩) hx_sat, map_functionalOrbitCutout_le hψ hΦ ⟨x, hx_cut, rfl⟩⟩

end SaturationCutout

section FunctionalRestriction

variable {S R X X' Y : Type*} [Semiring S] [Semiring R] [AddCommMonoid X] [Module S X]
  [Module R X] [AddCommMonoid X'] [Module S X'] [Module R X'] [AddCommMonoid Y] [Module S Y]
  [Module R Y] [SMul S R] [IsScalarTower S R X] [IsScalarTower S R Y]

/-- For a scalar tower `S → R`, the `S`-submodule of `x ∈ Q` with `μ x ∈ V` for all `μ ∈ Φ`. -/
def functionalRestriction (S : Type*) [Semiring S] [Module S X] [Module S Y] [SMul S R]
    [IsScalarTower S R X] [IsScalarTower S R Y] (Q : Submodule R X) (Φ : Set (X →ₗ[R] Y))
    (V : Submodule S Y) : Submodule S X where
  carrier := {x ∈ Q | ∀ μ ∈ Φ, μ x ∈ V}
  zero_mem' := ⟨Q.zero_mem, fun μ _ ↦ by simp⟩
  add_mem' hx hy := ⟨Q.add_mem hx.left hy.left, fun μ hμ ↦ by
    rw [map_add]; exact V.add_mem (hx.right μ hμ) (hy.right μ hμ)⟩
  smul_mem' s x hx := ⟨by
    rw [← smul_one_smul R s x]; exact Q.smul_mem (s • (1 : R)) hx.left, fun μ hμ ↦ by
    rw [← smul_one_smul R s x, map_smul, smul_one_smul]; exact V.smul_mem s (hx.right μ hμ)⟩
@[simp]
theorem mem_functionalRestriction {Q : Submodule R X} {Φ : Set (X →ₗ[R] Y)} {V : Submodule S Y}
    {x : X} : x ∈ functionalRestriction S Q Φ V ↔ x ∈ Q ∧ ∀ μ ∈ Φ, μ x ∈ V := Iff.rfl

/-- `functionalRestriction S Q Φ V` as an intersection of `Q.restrictScalars S` and preimages. -/
theorem functionalRestriction_eq_inf_iInf (Q : Submodule R X) (Φ : Set (X →ₗ[R] Y))
    (V : Submodule S Y) :
    functionalRestriction S Q Φ V =
      Q.restrictScalars S ⊓ ⨅ μ ∈ Φ, V.comap (μ.restrictScalars S) := by ext x; simp

/-- Functoriality of `functionalRestriction` along an `R`-linear map `f : X →ₗ[R] X'`. -/
theorem map_functionalRestriction_le [IsScalarTower S R X'] {Q : Submodule R X}
    {Q' : Submodule R X'} {Φ : Set (X →ₗ[R] Y)} {Φ' : Set (X' →ₗ[R] Y)} {V : Submodule S Y}
    {f : X →ₗ[R] X'} (hQ : Q.map f ≤ Q') (hΦ : ∀ μ ∈ Φ', μ.comp f ∈ Φ) :
    (functionalRestriction S Q Φ V).map (f.restrictScalars S) ≤
      functionalRestriction S Q' Φ' V := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hQ ⟨x, hx.left, rfl⟩, fun μ hμ ↦ hx.right (μ.comp f) (hΦ μ hμ)⟩

end FunctionalRestriction

end Submodule

end
