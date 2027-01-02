/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.MappingClassGroup
public import TauCeti.Geometry.Diffeomorphism.OrientationPreserving

/-!
# The orientation homomorphism on the smooth mapping class group

For a compact preconnected oriented manifold `M`, the orientation-preserving mapping class group
`Mod⁺(M) = MappingClassGroup.orientationPreserving o` is the kernel of a homomorphism
`MappingClassGroup.degreeHom : Mod(M) →* ℤˣ` sending an orientation-preserving class to `1` and an
orientation-reversing class to `-1`. Consequently `Mod⁺(M)` has index at most two and is normal in
`Mod(M)`.

This is the orientation interface on which the Nielsen–Thurston classification of mapping classes
is formulated (finite-order, reducible and pseudo-Anosov classes are considered in the
orientation-preserving group, and orientation reversal is controlled by `degreeHom`).

## Main results

* `TauCeti.MappingClassGroup.degreeHom`: the degree homomorphism on `Mod(M)`.
* `TauCeti.MappingClassGroup.degreeHom_mk`: its value on a representative.
* `TauCeti.MappingClassGroup.mem_orientationPreserving_iff_degreeHom_eq_one`: `Mod⁺(M)` is the
  kernel of the degree.
* `TauCeti.MappingClassGroup.ker_degreeHom`: the kernel identity.
* `TauCeti.MappingClassGroup.index_orientationPreserving_le_two`: `Mod⁺(M)` has index at most two.
* `TauCeti.MappingClassGroup.normal_orientationPreserving`: `Mod⁺(M)` is normal.
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace MappingClassGroup

variable {ι : Type*} [Fintype ι]

/-- The degree homomorphism on relative diffeomorphisms: the degree of a diffeomorphism fixing the
boundary pointwise. -/
private noncomputable def relativeDegreeHom (hn : (∞ : ℕ∞ω) ≠ 0)
    (o : Manifold.Orientation I M ι) :
    RelativeDiff I M ∞ (I.boundary M) →* ℤˣ :=
  (Diffeomorph.degreeHom (n := ∞) hn o).comp
    (Diffeomorph.fixingSubgroup (I := I) (n := ∞) (M := M) (I.boundary M)).subtype

/-- The degree homomorphism on `Mod(M)`. It sends an orientation-preserving mapping class to `1`
and an orientation-reversing one to `-1`. -/
noncomputable def degreeHom (hn : (∞ : ℕ∞ω) ≠ 0) (o : Manifold.Orientation I M ι) :
    MappingClassGroup I M →* ℤˣ :=
  lift (relativeDegreeHom hn o) fun f hf => by
    -- A path from the identity keeps the degree equal to `1`, since `Diff⁺(M)` is clopen in
    -- `Diff(M)` and contains the identity.
    have hγ : Joined ((1 : RelativeDiff I M ∞ (I.boundary M)) : Diff I M ∞) (f : Diff I M ∞) :=
      hf.map continuous_subtypeVal
    obtain ⟨γ⟩ := hγ
    let S : Set (Diff I M ∞) :=
      Diffeomorph.orientationPreservingSubgroup (n := ∞) (by simp) o
    have hclopen : IsClopen S :=
      Diffeomorph.isClopen_orientationPreservingSubgroup (n := ∞) (by simp) o
    have h1 : (1 : Diff I M ∞) ∈ S :=
      (Diffeomorph.orientationPreservingSubgroup (n := ∞) (by simp) o).one_mem
    have hpre : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
    have hsub : Set.range γ ⊆ S :=
      hpre.subset_isClopen hclopen
        ⟨1, by simpa using γ.source_mem_range, h1⟩
    have hfS : (f : Diff I M ∞) ∈ S := hsub γ.target_mem_range
    simpa [relativeDegreeHom] using
      (Diffeomorph.degreeHom_of_mem (hn := hn) (o := o) hfS)

/-- The degree of a mapping class is the degree of any representative. -/
@[simp]
theorem degreeHom_mk (hn : (∞ : ℕ∞ω) ≠ 0) (o : Manifold.Orientation I M ι)
    (f : RelativeDiff I M ∞ (I.boundary M)) :
    degreeHom hn o (mk I M f) = Diffeomorph.degreeHom (n := ∞) hn o (f : Diff I M ∞) := by
  simp [degreeHom, relativeDegreeHom]

/-- A mapping class lies in `Mod⁺(M)` exactly when its degree is `1`. -/
theorem mem_orientationPreserving_iff_degreeHom_eq_one
    (hn : (∞ : ℕ∞ω) ≠ 0) (o : Manifold.Orientation I M ι) (φ : MappingClassGroup I M) :
    φ ∈ orientationPreserving o ↔ degreeHom hn o φ = 1 := by
  constructor
  · intro hφ
    obtain ⟨f, hf, hfm⟩ := mem_orientationPreserving_iff.mp hφ
    rw [← hfm, degreeHom_mk]
    exact Diffeomorph.degreeHom_of_mem (hn := hn) (o := o)
      (Diffeomorph.mem_orientationPreservingSubgroup_iff.mpr hf)
  · intro hdeg
    obtain ⟨f, rfl⟩ := mk_surjective (I := I) (M := M) φ
    rw [degreeHom_mk] at hdeg
    have hf : (f : Diff I M ∞) ∈
        Diffeomorph.orientationPreservingSubgroup (n := ∞) (by simp) o :=
      (Diffeomorph.degreeHom_eq_one_iff (hn := hn) (o := o)).mp hdeg
    exact mem_orientationPreserving_iff.mpr
      ⟨f, Diffeomorph.mem_orientationPreservingSubgroup_iff.mp hf, rfl⟩

/-- The kernel of the degree homomorphism is `Mod⁺(M)`. -/
@[simp]
theorem ker_degreeHom (hn : (∞ : ℕ∞ω) ≠ 0) (o : Manifold.Orientation I M ι) :
    (degreeHom hn o).ker = orientationPreserving o :=
  Subgroup.ext fun φ =>
    (MonoidHom.mem_ker.trans (mem_orientationPreserving_iff_degreeHom_eq_one hn o φ).symm)

/-- `Mod⁺(M)` has index at most two in `Mod(M)`. -/
theorem index_orientationPreserving_le_two (hn : (∞ : ℕ∞ω) ≠ 0)
    (o : Manifold.Orientation I M ι) :
    (orientationPreserving o).index ≤ 2 := by
  rw [← ker_degreeHom hn o, Subgroup.index_ker]
  exact (Subgroup.card_le_card_group _).trans_eq
    (Nat.card_eq_fintype_card.trans Fintype.card_units_int)

/-- `Mod⁺(M)` is normal in `Mod(M)`. -/
theorem normal_orientationPreserving (hn : (∞ : ℕ∞ω) ≠ 0)
    (o : Manifold.Orientation I M ι) :
    (orientationPreserving o).Normal := by
  rw [← ker_degreeHom hn o]
  exact MonoidHom.normal_ker _

end MappingClassGroup

end TauCeti
