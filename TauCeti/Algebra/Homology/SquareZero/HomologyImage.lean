/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero

/-!
# Homology classes represented in a submodule

Let `d` be a square-zero linear endomorphism of a module `M`, and let `V` be a submodule of `M`,
not assumed to be preserved by `d`. The classes in the homology `ker d ⧸ im d` represented by a
cycle lying in `V` form a submodule `d.homologyImage hd V`. When `V` runs over the graded parts of
a module on which `d` is homogeneous, these are the graded parts of the homology; the parts may be
indexed by any type, as for the modules graded by `G`-sets of bordered Floer theory.

A chain map carrying `V` into `W` carries the classes represented in `V` into those represented in
`W`. If it has an inverse on homology induced by a chain map carrying `W` into `V`, the two
submodules correspond (`LinearMap.map_homologyMap_homologyImage_eq`).

This is the version for `LinearMap.homology` of `HomologicalComplex.moduleCatHomologyImage`, which
treats the homology of a complex of modules.

## Main definitions

* `LinearMap.homologyImage`: the homology classes represented by a cycle in a submodule.

## Main results

* `LinearMap.homologyImage_le_comap_homologyMap`: chain maps respect the construction.
* `LinearMap.map_homologyMap_homologyImage_eq`: maps inverse to each other on homology identify the
  classes represented in corresponding submodules.
-/

public section

namespace LinearMap

section Ring

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M] {d : M →ₗ[S] M}

variable (d) in
/-- The homology classes of a square-zero endomorphism `d` represented by a cycle lying in the
submodule `V`. -/
noncomputable def homologyImage (hd : d ∘ₗ d = 0) (V : Submodule S M) :
    Submodule S (d.homology hd) :=
  (V.comap (ker d).subtype).map (d.homologyπ hd)

/-- A homology class lies in `d.homologyImage hd V` exactly when it is represented by a cycle lying
in `V`. -/
theorem mem_homologyImage_iff {hd : d ∘ₗ d = 0} {V : Submodule S M} {c : d.homology hd} :
    c ∈ d.homologyImage hd V ↔ ∃ z : ker d, (z : M) ∈ V ∧ d.homologyπ hd z = c :=
  Iff.rfl

/-- The class of a cycle lying in `V` is represented in `V`. -/
theorem homologyπ_mem_homologyImage (hd : d ∘ₗ d = 0) {V : Submodule S M} {z : ker d}
    (hz : (z : M) ∈ V) : d.homologyπ hd z ∈ d.homologyImage hd V :=
  mem_homologyImage_iff.2 ⟨z, hz, rfl⟩

variable (d) in
/-- Classes represented in a smaller submodule are represented in a larger one. -/
theorem homologyImage_mono (hd : d ∘ₗ d = 0) : Monotone (d.homologyImage hd) :=
  fun _ _ h ↦ Submodule.map_mono (Submodule.comap_mono h)

/-- Every class is represented in the whole module. -/
@[simp]
theorem homologyImage_top (hd : d ∘ₗ d = 0) : d.homologyImage hd ⊤ = ⊤ := by
  rw [homologyImage, Submodule.comap_top, Submodule.map_top, range_eq_top]
  exact d.homologyπ_surjective hd

/-- Only the zero class is represented in the zero submodule. -/
@[simp]
theorem homologyImage_bot (hd : d ∘ₗ d = 0) : d.homologyImage hd ⊥ = ⊥ := by
  rw [homologyImage, Submodule.comap_bot, Submodule.ker_subtype, Submodule.map_bot]

end Ring

section Map

variable {S T M N : Type*} [Ring S] [Ring T] [AddCommGroup M] [Module S M] [AddCommGroup N]
  [Module T N] {σ : S →+* T} {d : M →ₗ[S] M} {e : N →ₗ[T] N}

/-- **Chain maps respect the construction**: if `f` carries `V` into `W`, it carries the classes
represented in `V` to classes represented in `W`. -/
theorem homologyImage_le_comap_homologyMap {f : M →ₛₗ[σ] N} (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₛₗ d = e ∘ₛₗ f) {V : Submodule S M} {W : Submodule T N} (hVW : V ≤ W.comap f) :
    d.homologyImage hd V ≤ (e.homologyImage he W).comap (homologyMap f hd he hf) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨⟨f z, map_mem_ker_of_comp_eq (d := d) (e := e) f hf z.property⟩, hVW hz,
    (homologyMap_homologyπ f hd he hf z.property).symm⟩

end Map

section Equiv

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {d : M →ₗ[S] M} {e : N →ₗ[S] N}

/-- **Corresponding submodules have corresponding classes.** Let `f` and `g` be chain maps carrying
`V` into `W` and `W` into `V`, with `f ∘ g` the identity on homology. Then `f` maps the classes
represented in `V` onto those represented in `W`. -/
theorem map_homologyMap_homologyImage_eq {f : M →ₗ[S] N} {g : N →ₗ[S] M} {hd : d ∘ₗ d = 0}
    {he : e ∘ₗ e = 0} {hf : f ∘ₗ d = e ∘ₗ f} (hg : g ∘ₗ e = d ∘ₗ g)
    (hfg : Function.RightInverse (homologyMap g he hd hg) (homologyMap f hd he hf))
    {V : Submodule S M} {W : Submodule S N} (hVW : V ≤ W.comap f) (hWV : W ≤ V.comap g) :
    (d.homologyImage hd V).map (homologyMap f hd he hf) = e.homologyImage he W :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 (homologyImage_le_comap_homologyMap hd he hf hVW))
    fun c hc ↦ ⟨_, homologyImage_le_comap_homologyMap he hd hg hWV hc, hfg c⟩

end Equiv

end LinearMap
