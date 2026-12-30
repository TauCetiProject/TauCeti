/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Path
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass.Continuous

/-!
# From path classes of diffeotopies to the universal covering group

Let `S` be a group of diffeomorphisms of a manifold `M`. The path classes through `S`
(`TauCeti.Diffeotopy.PathClass S`) are the *smooth* isotopies of the identity through `S`, modulo
*smooth* homotopies through `S` which fix both ends. Let `G` be a topological group of
diffeomorphisms containing `S`, given as a homomorphism `ι : G → Diff(M)` which is an embedding for
the weak Whitney topology on the maps `M → M`. A point of the universal covering group
`UniversalCover (1 : G)` is a *continuous* path from `1`, modulo *continuous* homotopies which fix
both ends.

A smooth isotopy through `S` traces a continuous path in `G`, and smoothly homotopic isotopies trace
homotopic paths, so there is a comparison homomorphism

`TauCeti.Diffeotopy.PathClass.toUniversalCover : PathClass S → UniversalCover (1 : G)`

over the diffeomorphisms: the endpoint of the image is the final diffeomorphism of the class. It is
injective when continuously homotopic isotopies are smoothly homotopic, and surjective when every
continuous path is homotopic to a smooth isotopy. These two smoothing statements depend on `S`; for
the symplectomorphisms of a compact symplectic manifold they come from the Weinstein chart of the
diagonal.

## Main definitions

* `TauCeti.Diffeotopy.PathClass.toUniversalCover`: the comparison homomorphism.

## Main results

* `TauCeti.Diffeotopy.PathClass.toUniversalCover_mk`: the image of the class of an isotopy is the
  class of the path it traces.
* `TauCeti.Diffeotopy.PathClass.apply_proj_toUniversalCover`: the endpoint of the image is the final
  diffeomorphism.
* `TauCeti.Diffeotopy.PathClass.toUniversalCover_injective`,
  `TauCeti.Diffeotopy.PathClass.toUniversalCover_surjective`: the comparison homomorphism is
  injective or surjective when homotopies or paths can be smoothed.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 10.2 (the universal cover of the identity component of the symplectomorphism group).
-/

public section

noncomputable section

open Topology
open scoped Manifold ContDiff unitInterval TauCeti.ManifoldWeakWhitney

namespace TauCeti.Diffeotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J n M]
  {S : Subgroup (M ≃ₘ^n⟮J, J⟯ M)} {Φ Ψ : Diffeotopy J n M}
  {G : Type*} [Group G] [TopologicalSpace G] {ι : G →* M ≃ₘ^n⟮J, J⟯ M}

/-- **A diffeotopy through `S` traces a continuous path** in every topological group `G` of
diffeomorphisms which contains `S` and carries the weak Whitney topology. -/
theorem exists_path_forall_eq_timeSlice (hι : IsEmbedding fun g ↦ (ι g).toContMDiffMap)
    (hS : S ≤ ι.range) (hΦ : Φ ∈ sliceSubgroup S) :
    ∃ (g : G) (p : Path 1 g), ∀ t, ι (p t) = Φ.timeSlice t := by
  choose k hk using fun t ↦ hS (mem_sliceSubgroup.1 hΦ t)
  have hinj : Function.Injective ι := fun a b hab ↦ hι.injective (by simp only [hab])
  exact ⟨k 1, { toFun := k
                continuous_toFun := hι.isInducing.continuous_iff.2 <| by
                  simpa only [Function.comp_def, hk] using Φ.continuous_toContMDiffMap_timeSlice
                source' := hinj (by rw [hk, timeSlice_zero, map_one, Diffeomorph.one_def])
                target' := rfl }, hk⟩

/-- Diffeotopies which are homotopic through `S` trace paths with the same class in the universal
cover. -/
private theorem HomotopicWith.universalCover_mk_eq
    (hι : IsEmbedding fun g ↦ (ι g).toContMDiffMap) (hS : S ≤ ι.range) (h : HomotopicWith S Φ Ψ)
    {g g' : G} {p : Path 1 g} {q : Path 1 g'} (hp : ∀ t, ι (p t) = Φ.timeSlice t)
    (hq : ∀ t, ι (q t) = Ψ.timeSlice t) :
    UniversalCover.mk g (.mk p) = UniversalCover.mk g' (.mk q) := by
  have hinj : Function.Injective ι := fun a b hab ↦ hι.injective (by simp only [hab])
  obtain rfl : g = g' := hinj <| by
    rw [← p.target, hp, ← q.target, hq, ← final_def, ← final_def, h.final_eq]
  exact congrArg _ (Path.Homotopic.Quotient.eq.2 (h.path_homotopic ι hι hS hp hq))

namespace PathClass

variable [IsTopologicalGroup G] {hn : n ≤ ∞}

variable (hn) in
/-- The class in the universal cover of the path traced by a diffeotopy through `S`, as a
homomorphism. -/
private def sliceToUniversalCover (hι : IsEmbedding fun g ↦ (ι g).toContMDiffMap)
    (hS : S ≤ ι.range) : sliceSubgroup S →* UniversalCover (1 : G) :=
  MonoidHom.mk' (fun Φ ↦
      .mk _ (.mk (exists_path_forall_eq_timeSlice hι hS Φ.property).choose_spec.choose))
    fun Φ Ψ ↦ by
      have h (Φ : sliceSubgroup S) :=
        (exists_path_forall_eq_timeSlice hι hS Φ.property).choose_spec.choose_spec
      rw [UniversalCover.mk_mul_mk]
      refine (HomotopicWith.refl (Φ * Ψ).property).universalCover_mk_eq hι hS (h _) fun t ↦ ?_
      rw [Path.cast_coe, Path.mul_apply, map_mul, h, h, Subgroup.coe_mul, timeSlice_mul]

variable (S hn) in
/-- **The comparison of path classes with the universal covering group.** Let `G` be a topological
group of diffeomorphisms which contains `S` and carries the weak Whitney topology. The class of a
smooth isotopy through `S`, modulo smooth homotopy through `S`, is sent to the class of the path it
traces in `G`, modulo homotopy. -/
def toUniversalCover (hι : IsEmbedding fun g ↦ (ι g).toContMDiffMap) (hS : S ≤ ι.range) :
    PathClass S hn →* UniversalCover (1 : G) :=
  (homotopicWithCon S hn).lift (sliceToUniversalCover hι hS) fun Φ Ψ h ↦ (Con.ker_rel _).2 <|
    ((homotopicWithCon_apply _ _ _).1 h).universalCover_mk_eq hι hS
      (exists_path_forall_eq_timeSlice hι hS Φ.property).choose_spec.choose_spec
      (exists_path_forall_eq_timeSlice hι hS Ψ.property).choose_spec.choose_spec

variable (hι : IsEmbedding fun g ↦ (ι g).toContMDiffMap) (hS : S ≤ ι.range)

/-- **The comparison homomorphism sends the class of an isotopy to the class of the path it
traces.** -/
theorem toUniversalCover_mk (Φ : sliceSubgroup S) {g : G} {p : Path 1 g}
    (hp : ∀ t, ι (p t) = (Φ : Diffeotopy J n M).timeSlice t) :
    toUniversalCover S hn hι hS (mk S hn Φ) = .mk g (.mk p) := by
  rw [mk_def, toUniversalCover]
  refine (Con.lift_mk' _ _).trans ?_
  exact (HomotopicWith.refl Φ.property).universalCover_mk_eq hι hS
    (exists_path_forall_eq_timeSlice hι hS Φ.property).choose_spec.choose_spec hp

/-- **The comparison homomorphism lies over the diffeomorphisms**: the endpoint of the image of a
path class is its final diffeomorphism. -/
@[simp]
theorem apply_proj_toUniversalCover (γ : PathClass S hn) :
    ι (toUniversalCover S hn hι hS γ).proj = final S hn γ := by
  obtain ⟨Φ, rfl⟩ := mk_surjective γ
  obtain ⟨g, p, hp⟩ := exists_path_forall_eq_timeSlice hι hS Φ.property
  rw [toUniversalCover_mk hι hS Φ hp, final_mk, final_def, ← hp, p.target]

/-- If isotopies through `S` which trace homotopic paths in `G` are homotopic through `S`, then the
comparison homomorphism is injective. -/
theorem toUniversalCover_injective
    (h : ∀ {g : G} {p q : Path 1 g} {Φ Ψ : Diffeotopy J n M}, (∀ t, ι (p t) = Φ.timeSlice t) →
      (∀ t, ι (q t) = Ψ.timeSlice t) → p.Homotopic q → HomotopicWith S Φ Ψ) :
    Function.Injective (toUniversalCover S hn hι hS) := by
  intro γ γ' hγ
  obtain ⟨Φ, rfl⟩ := mk_surjective γ
  obtain ⟨Ψ, rfl⟩ := mk_surjective γ'
  obtain ⟨g, p, hp⟩ := exists_path_forall_eq_timeSlice hι hS Φ.property
  obtain ⟨g', q, hq⟩ := exists_path_forall_eq_timeSlice hι hS Ψ.property
  rw [toUniversalCover_mk hι hS Φ hp, toUniversalCover_mk hι hS Ψ hq] at hγ
  obtain ⟨rfl, hpq⟩ := UniversalCover.mk.inj hγ
  exact mk_eq_mk_iff.2 (h hp hq (Path.Homotopic.Quotient.eq.1 (eq_of_heq hpq)))

/-- If every path from `1` in `G` is homotopic to the path traced by an isotopy through `S`, then
the comparison homomorphism is surjective. -/
theorem toUniversalCover_surjective
    (h : ∀ {g : G} (γ : Path 1 g), ∃ Φ ∈ sliceSubgroup S, ∃ p : Path 1 g,
      (∀ t, ι (p t) = Φ.timeSlice t) ∧ γ.Homotopic p) :
    Function.Surjective (toUniversalCover S hn hι hS) := by
  rintro ⟨g, c⟩
  induction c using Path.Homotopic.Quotient.ind with | mk γ
  obtain ⟨Φ, hΦ, p, hp, hγp⟩ := h γ
  exact ⟨mk S hn ⟨Φ, hΦ⟩, (toUniversalCover_mk hι hS ⟨Φ, hΦ⟩ hp).trans
    (congrArg _ (Path.Homotopic.Quotient.eq.2 hγp.symm))⟩

end PathClass

end TauCeti.Diffeotopy
