/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.RestrictScalars

/-!
# Functional cutouts and functoriality of equivariant form submodules

This file models submodules cut out by families of equivariant linear forms and proves their
functoriality along intertwining linear maps, as used in the construction and functoriality of
Kisin-type lattices. It provides three general constructions:

* `LinearMap.equivariantFunctionals`: `R`-linear maps `μ : X →ₗ[R] Y` whose composition `μ ∘ ι`
  with a map `ι : L → X` is `G`-equivariant, together with pullback along intertwining maps.
* `Submodule.functionalOrbitCutout`: the `R`-submodule of elements whose orbit under a family of
  semilinear endomorphisms `ψ i : X →ₛₗ[σ i] X` is mapped into `W i` by every functional `μ ∈ Φ`.
* `Submodule.functionalRestriction`: for a scalar tower `S → R`, the `S`-submodule of an
  `R`-submodule `Q` consisting of elements mapped into an `S`-submodule `V` by every `μ ∈ Φ`.

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/Modules.lean` (`forms`, `kisinAinf`, `valueFieldPoints`,
`frobKisinAinf`, `Hom.comp_wittMap_mem_forms`, `Hom.wittMap_mem_kisinAinf`,
`Hom.wittMap_mem_kisinModule`, and `Hom.wittMap_mem_frobKisinAinf`).
-/

public section

namespace LinearMap

section EquivariantFunctionals

variable {R X Y L : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- `R`-linear maps `μ : X →ₗ[R] Y` such that `μ ∘ ι : L → Y` is `G`-equivariant. -/
def equivariantFunctionals (G : Type*) [SMul G L] [SMul G Y] (ι : L → X) : Set (X →ₗ[R] Y) :=
  {μ | ∀ (t : L) (g : G), μ (ι (g • t)) = g • μ (ι t)}

@[simp]
theorem mem_equivariantFunctionals {G : Type*} [SMul G L] [SMul G Y] {ι : L → X} {μ : X →ₗ[R] Y} :
    μ ∈ equivariantFunctionals G ι ↔ ∀ (t : L) (g : G), μ (ι (g • t)) = g • μ (ι t) := Iff.rfl

/-- Pullback of a `G`-equivariant functional along an intertwining linear map. -/
theorem comp_mem_equivariantFunctionals {X' L' G : Type*} [AddCommMonoid X'] [Module R X']
    [SMul G L] [SMul G L'] [SMul G Y] {ι : L → X} {ι' : L' → X'} {F : L → L'}
    (hF : ∀ (g : G) (t : L), F (g • t) = g • F t) {f : X →ₗ[R] X'}
    (hf : ∀ t : L, f (ι t) = ι' (F t)) {μ : X' →ₗ[R] Y}
    (hμ : μ ∈ equivariantFunctionals G ι') :
    μ.comp f ∈ equivariantFunctionals G ι := fun t g ↦ by
  simp only [LinearMap.comp_apply, hf, hF]; exact hμ (F t) g

/-- Pullback of a linear map `μ : X' →ₗ[R] Y` along `f : X →ₗ[R] X'` preserves membership of
`μ (e (ι t))` in `W`, provided `f` intertwines `ι` with `ι'` (via `F`) and `e` with `e'`. -/
theorem comp_apply_mem_of_intertwine {X' L' : Type*} [AddCommMonoid X'] [Module R X']
    {ι : L → X} {ι' : L' → X'} {F : L → L'} {f : X →ₗ[R] X'} (hf : ∀ t : L, f (ι t) = ι' (F t))
    {e : X → X} {e' : X' → X'} (he : ∀ x : X, f (e x) = e' (f x)) {W : Set Y}
    {μ : X' →ₗ[R] Y} (hW : ∀ t' : L', μ (e' (ι' t')) ∈ W) (t : L) :
    (μ.comp f) (e (ι t)) ∈ W := by
  simp only [LinearMap.comp_apply, he, hf]; exact hW (F t)

end EquivariantFunctionals

end LinearMap

namespace Submodule

section FunctionalOrbitCutout

variable {R X Y : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- The `R`-submodule of `x : X` with `μ (ψ i x) ∈ W i` for all `i` and `μ ∈ Φ`. -/
def functionalOrbitCutout {ι : Sort*} {σ : ι → R →+* R} (ψ : (i : ι) → X →ₛₗ[σ i] X)
    (Φ : Set (X →ₗ[R] Y)) (W : ι → Submodule R Y) : Submodule R X :=
  ⨅ (i : ι) (μ ∈ Φ), (W i).comap (μ.comp (ψ i))

@[simp]
theorem mem_functionalOrbitCutout {ι : Sort*} {σ : ι → R →+* R} {ψ : (i : ι) → X →ₛₗ[σ i] X}
    {Φ : Set (X →ₗ[R] Y)} {W : ι → Submodule R Y} {x : X} :
    x ∈ functionalOrbitCutout ψ Φ W ↔ ∀ i, ∀ μ ∈ Φ, μ (ψ i x) ∈ W i := by
  simp [functionalOrbitCutout]

/-- `comap` of `functionalOrbitCutout` along `η` composes the orbit family `ψ` with `η`. -/
@[simp]
theorem comap_functionalOrbitCutout {ι : Sort*} {σ σ' : ι → R →+* R} {τ : R →+* R}
    [∀ i, RingHomCompTriple τ (σ i) (σ' i)] (ψ : (i : ι) → X →ₛₗ[σ i] X) (Φ : Set (X →ₗ[R] Y))
    (W : ι → Submodule R Y) (η : X →ₛₗ[τ] X) :
    (functionalOrbitCutout ψ Φ W).comap η =
      functionalOrbitCutout (σ := σ') (fun i ↦ (ψ i).comp η) Φ W := by
  ext x; simp

/-- Functoriality of `functionalOrbitCutout` along an intertwining linear map. -/
theorem map_functionalOrbitCutout_le {X' : Type*} [AddCommMonoid X'] [Module R X'] {ι : Sort*}
    {σ : ι → R →+* R} {ψ : (i : ι) → X →ₛₗ[σ i] X} {ψ' : (i : ι) → X' →ₛₗ[σ i] X'}
    {Φ : Set (X →ₗ[R] Y)} {Φ' : Set (X' →ₗ[R] Y)} {W : ι → Submodule R Y}
    {f : X →ₗ[R] X'} (hψ : ∀ i x, f (ψ i x) = ψ' i (f x)) (hΦ : ∀ μ ∈ Φ', μ.comp f ∈ Φ) :
    (functionalOrbitCutout ψ Φ W).map f ≤ functionalOrbitCutout ψ' Φ' W := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_functionalOrbitCutout]
  intro i μ hμ
  rw [← hψ]; exact (mem_functionalOrbitCutout.mp hx) i (μ.comp f) (hΦ μ hμ)

end FunctionalOrbitCutout

section FunctionalRestriction

variable {R X Y : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- For a scalar tower `S → R`, the `S`-submodule of `x ∈ Q` with `μ x ∈ V` for all `μ ∈ Φ`. -/
def functionalRestriction (S : Type*) [Semiring S] [Module S X] [Module S Y] [SMul S R]
    [IsScalarTower S R X] [IsScalarTower S R Y] (Q : Submodule R X) (Φ : Set (X →ₗ[R] Y))
    (V : Submodule S Y) : Submodule S X :=
  Q.restrictScalars S ⊓ ⨅ μ ∈ Φ, V.comap (μ.restrictScalars S)

@[simp]
theorem mem_functionalRestriction {S : Type*} [Semiring S] [Module S X] [Module S Y] [SMul S R]
    [IsScalarTower S R X] [IsScalarTower S R Y] {Q : Submodule R X} {Φ : Set (X →ₗ[R] Y)}
    {V : Submodule S Y} {x : X} :
    x ∈ functionalRestriction S Q Φ V ↔ x ∈ Q ∧ ∀ μ ∈ Φ, μ x ∈ V := by
  simp [functionalRestriction]

/-- Functoriality of `functionalRestriction` along an `R`-linear map `f : X →ₗ[R] X'`. -/
theorem map_functionalRestriction_le {S X' : Type*} [Semiring S] [Module S X] [Module S Y]
    [AddCommMonoid X'] [Module S X'] [Module R X'] [SMul S R] [IsScalarTower S R X]
    [IsScalarTower S R X'] [IsScalarTower S R Y] {Q : Submodule R X} {Q' : Submodule R X'}
    {Φ : Set (X →ₗ[R] Y)} {Φ' : Set (X' →ₗ[R] Y)} {V : Submodule S Y} {f : X →ₗ[R] X'}
    (hQ : Q.map f ≤ Q') (hΦ : ∀ μ ∈ Φ', μ.comp f ∈ Φ) :
    (functionalRestriction S Q Φ V).map (f.restrictScalars S) ≤
      functionalRestriction S Q' Φ' V := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxQ, hxΦ⟩ := mem_functionalRestriction.mp hx
  exact mem_functionalRestriction.mpr
    ⟨hQ ⟨x, hxQ, rfl⟩, fun μ hμ ↦ hxΦ (μ.comp f) (hΦ μ hμ)⟩

end FunctionalRestriction

end Submodule

end
