/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.RestrictScalars

/-!
# Linear-map cutouts and linear maps with equivariant composition

This file models submodules cut out by families of linear maps and proves their
functoriality along intertwining linear maps, as used in the construction and functoriality of
Kisin-type lattices. It provides three general constructions:

* `LinearMap.linearMapsWithEquivariantComp`: `R`-linear maps `μ : X →ₗ[R] Y` whose composition
  `μ ∘ ι`
  with a map `ι : L → X` is `G`-equivariant, together with pullback along intertwining maps.
* `Submodule.linearMapFamilyCutout`: the `R`-submodule of elements whose images under an indexed
  family of semilinear endomorphisms `ψ i : X →ₛₗ[σ i] X` are mapped into `W i` by every
  `μ ∈ Φ`.
* `Submodule.restrictScalarsLinearMapCutout`: for a scalar tower `S → R`, the `S`-submodule of an
  `R`-submodule `Q` consisting of elements mapped into an `S`-submodule `V` by every `μ ∈ Φ`.

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/Modules.lean` (`forms`, `kisinAinf`, `valueFieldPoints`,
`frobKisinAinf`, `Hom.comp_wittMap_mem_forms`, `Hom.wittMap_mem_kisinAinf`,
`Hom.wittMap_mem_kisinModule`, and `Hom.wittMap_mem_frobKisinAinf`).
-/

public section

namespace LinearMap

section LinearMapsWithEquivariantComp

variable {R X Y L : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- `R`-linear maps `μ : X →ₗ[R] Y` such that `μ ∘ ι : L → Y` is `G`-equivariant. -/
def linearMapsWithEquivariantComp (G : Type*) [SMul G L] [SMul G Y] (ι : L → X) : Set (X →ₗ[R] Y) :=
  {μ | ∀ (t : L) (g : G), μ (ι (g • t)) = g • μ (ι t)}

@[simp]
theorem mem_linearMapsWithEquivariantComp {G : Type*} [SMul G L] [SMul G Y] {ι : L → X}
    {μ : X →ₗ[R] Y} :
    μ ∈ linearMapsWithEquivariantComp G ι ↔
      ∀ (t : L) (g : G), μ (ι (g • t)) = g • μ (ι t) :=
  Iff.rfl

/-- Pullback along an intertwining linear map preserves having `G`-equivariant composition. -/
theorem comp_mem_linearMapsWithEquivariantComp {X' L' G : Type*} [AddCommMonoid X'] [Module R X']
    [SMul G L] [SMul G L'] [SMul G Y] {ι : L → X} {ι' : L' → X'} {F : L → L'}
    (hF : ∀ (g : G) (t : L), F (g • t) = g • F t) {f : X →ₗ[R] X'}
    (hf : ∀ t : L, f (ι t) = ι' (F t)) {μ : X' →ₗ[R] Y}
    (hμ : μ ∈ linearMapsWithEquivariantComp G ι') :
    μ.comp f ∈ linearMapsWithEquivariantComp G ι := fun t g ↦ by
  simp only [LinearMap.comp_apply, hf, hF]; exact hμ (F t) g

end LinearMapsWithEquivariantComp

end LinearMap

namespace Submodule

section LinearMapFamilyCutout

variable {R X Y : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- The `R`-submodule of `x : X` with `μ (ψ i x) ∈ W i` for all `i` and `μ ∈ Φ`. -/
def linearMapFamilyCutout {ι : Sort*} {σ : ι → R →+* R} (ψ : (i : ι) → X →ₛₗ[σ i] X)
    (Φ : Set (X →ₗ[R] Y)) (W : ι → Submodule R Y) : Submodule R X :=
  ⨅ (i : ι) (μ ∈ Φ), (W i).comap (μ.comp (ψ i))

@[simp]
theorem mem_linearMapFamilyCutout {ι : Sort*} {σ : ι → R →+* R} {ψ : (i : ι) → X →ₛₗ[σ i] X}
    {Φ : Set (X →ₗ[R] Y)} {W : ι → Submodule R Y} {x : X} :
    x ∈ linearMapFamilyCutout ψ Φ W ↔ ∀ i, ∀ μ ∈ Φ, μ (ψ i x) ∈ W i := by
  simp [linearMapFamilyCutout]

/-- `comap` of `linearMapFamilyCutout` along `η` composes the family `ψ` with `η`. -/
@[simp]
theorem comap_linearMapFamilyCutout {ι : Sort*} {σ σ' : ι → R →+* R} {τ : R →+* R}
    [∀ i, RingHomCompTriple τ (σ i) (σ' i)] (ψ : (i : ι) → X →ₛₗ[σ i] X) (Φ : Set (X →ₗ[R] Y))
    (W : ι → Submodule R Y) (η : X →ₛₗ[τ] X) :
    (linearMapFamilyCutout ψ Φ W).comap η =
      linearMapFamilyCutout (σ := σ') (fun i ↦ (ψ i).comp η) Φ W := by
  ext x; simp

/-- Functoriality of `linearMapFamilyCutout` along an intertwining linear map. -/
theorem map_linearMapFamilyCutout_le {X' : Type*} [AddCommMonoid X'] [Module R X'] {ι : Sort*}
    {σ : ι → R →+* R} {ψ : (i : ι) → X →ₛₗ[σ i] X} {ψ' : (i : ι) → X' →ₛₗ[σ i] X'}
    {Φ : Set (X →ₗ[R] Y)} {Φ' : Set (X' →ₗ[R] Y)} {W : ι → Submodule R Y}
    {f : X →ₗ[R] X'} (hψ : ∀ i x, f (ψ i x) = ψ' i (f x)) (hΦ : ∀ μ ∈ Φ', μ.comp f ∈ Φ) :
    (linearMapFamilyCutout ψ Φ W).map f ≤ linearMapFamilyCutout ψ' Φ' W := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_linearMapFamilyCutout]
  intro i μ hμ
  rw [← hψ]; exact (mem_linearMapFamilyCutout.mp hx) i (μ.comp f) (hΦ μ hμ)

end LinearMapFamilyCutout

section RestrictScalarsLinearMapCutout

variable {R X Y : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- For a scalar tower `S → R`, the `S`-submodule of `x ∈ Q` with `μ x ∈ V` for all `μ ∈ Φ`. -/
def restrictScalarsLinearMapCutout (S : Type*) [Semiring S] [Module S X] [Module S Y] [SMul S R]
    [IsScalarTower S R X] [IsScalarTower S R Y] (Q : Submodule R X) (Φ : Set (X →ₗ[R] Y))
    (V : Submodule S Y) : Submodule S X :=
  Q.restrictScalars S ⊓ ⨅ μ ∈ Φ, V.comap (μ.restrictScalars S)

@[simp]
theorem mem_restrictScalarsLinearMapCutout {S : Type*} [Semiring S] [Module S X] [Module S Y]
    [SMul S R] [IsScalarTower S R X] [IsScalarTower S R Y] {Q : Submodule R X}
    {Φ : Set (X →ₗ[R] Y)}
    {V : Submodule S Y} {x : X} :
    x ∈ restrictScalarsLinearMapCutout S Q Φ V ↔ x ∈ Q ∧ ∀ μ ∈ Φ, μ x ∈ V := by
  simp [restrictScalarsLinearMapCutout]

/-- Functoriality of `restrictScalarsLinearMapCutout` along an `R`-linear map `f : X →ₗ[R] X'`. -/
theorem map_restrictScalarsLinearMapCutout_le {S X' : Type*} [Semiring S] [Module S X]
    [Module S Y]
    [AddCommMonoid X'] [Module S X'] [Module R X'] [SMul S R] [IsScalarTower S R X]
    [IsScalarTower S R X'] [IsScalarTower S R Y] {Q : Submodule R X} {Q' : Submodule R X'}
    {Φ : Set (X →ₗ[R] Y)} {Φ' : Set (X' →ₗ[R] Y)} {V : Submodule S Y} {f : X →ₗ[R] X'}
    (hQ : Q.map f ≤ Q') (hΦ : ∀ μ ∈ Φ', μ.comp f ∈ Φ) :
    (restrictScalarsLinearMapCutout S Q Φ V).map (f.restrictScalars S) ≤
      restrictScalarsLinearMapCutout S Q' Φ' V := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxQ, hxΦ⟩ := mem_restrictScalarsLinearMapCutout.mp hx
  exact mem_restrictScalarsLinearMapCutout.mpr
    ⟨hQ ⟨x, hxQ, rfl⟩, fun μ hμ ↦ hxΦ (μ.comp f) (hΦ μ hμ)⟩

end RestrictScalarsLinearMapCutout

end Submodule

end
