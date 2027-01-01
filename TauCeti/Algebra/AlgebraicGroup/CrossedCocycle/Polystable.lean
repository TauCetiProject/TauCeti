/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.CrossedCocycle
import TauCeti.GroupTheory.Finiteness

/-!
# Polystable crossed cocycles

Let a monoid `Q` act on an affine group `G = Spec H` over `k`, and let `q : Γ →* Q` be a
homomorphism. If `Γ` is small relative to the universe of `H`, then the crossed cocycles of `Γ` with
values in `G` are the points of an affine scheme in this universe. Without this condition, such a
scheme does not always exist. If the group `Γ` is finitely generated and `G` is of finite type, then
the scheme exists and is of finite type, and one can ask if the gauge orbit of a crossed cocycle
`c : Γ → G(k)` is closed in it. For a general group `Γ` this file uses the tuples of values instead.
The crossed cocycle `c` is called polystable if each tuple of elements of `Γ` is a part of a tuple
`ε` such that the orbit of the tuple `c ∘ ε` is closed. The name is the one of geometric invariant
theory for a point with a closed orbit.

If `Γ` is finitely generated, then `c` is polystable exactly when its gauge orbit is closed. Over an
algebraically closed field and for `G` of finite type, one tuple is sufficient for each `Γ`: `c` is
polystable exactly when there is a tuple `δ` such that the orbit of `c ∘ δ` is closed, and such that
each gauge transformation that fixes the values of `c` at `δ` fixes `c`.

## Main definitions

* `TauCeti.crossedCocycleFunctor.IsPolystable`: each tuple of elements of `Γ` is a part of a tuple
  at which the values of the crossed cocycle have a closed orbit.

## Main results

* `TauCeti.crossedCocycleFunctor.isPolystable_congr`: the condition depends only on the action of
  `Γ` on `G`.
* `WithConv.isPolystable_smul_iff`: the condition is invariant under gauge transformations.
* `Function.Surjective.isPolystable_comap_iff`: the condition is preserved and reflected by the
  restriction along a surjective homomorphism.
* `TauCeti.crossedCocycleFunctor.IsPolystable.exists_hasClosedGaugeOrbit_and_determinesStabilizer`:
  for `H` Noetherian, one tuple with a closed orbit determines the stabilizer.
* `TauCeti.crossedCocycleFunctor.isPolystable_iff_exists_hasClosedGaugeOrbit_and_forall_smul_eq`:
  the criterion with one tuple.
* `TauCeti.crossedCocycleFunctor.isPolystable_iff_hasClosedGaugeOrbit`: for a finitely generated
  group, the polystable crossed cocycles are those with a closed gauge orbit.

## References

* G. Böckle, M. Harris, C. Khare, J. A. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, arXiv:1609.03491, Section 4.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti.crossedCocycleFunctor

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

section CommRing

variable {k H : Type u} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] {Q : Type v} [Monoid Q]
  (φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q n) = φ T q (𝐏[k, H].map f n))
  {Γ : Type w} [Group Γ] {q : Γ →* Q}

/-- A crossed cocycle `c` of a group `Γ` with values in the rational points of an affine group is
polystable if each tuple of elements of `Γ` is a part of a tuple `ε` such that the orbit of the
tuple `c ∘ ε` under gauge transformations is closed. For a finitely generated group this says that
the gauge orbit of `c` is closed, by `isPolystable_iff_hasClosedGaugeOrbit`. -/
def IsPolystable (c : CrossedCocycle ((φ (.of k k)).comp q)) : Prop :=
  ∀ (n : ℕ) (δ : Fin n → Γ), ∃ (m : ℕ) (ε : Fin m → Γ) (t : Fin n → Fin m), ε ∘ t = δ ∧
    HasClosedGaugeOrbit 𝐏[k, H] φ hφ (𝟙 _) (θ := q.comp (FreeGroup.lift ε))
      (c.comap (FreeGroup.lift ε))

variable {φ hφ} {c : CrossedCocycle ((φ (.of k k)).comp q)}

/-- The tuples in the definition of a polystable crossed cocycle. -/
theorem isPolystable_iff : IsPolystable φ hφ c ↔
    ∀ (n : ℕ) (δ : Fin n → Γ), ∃ (m : ℕ) (ε : Fin m → Γ) (t : Fin n → Fin m), ε ∘ t = δ ∧
      HasClosedGaugeOrbit 𝐏[k, H] φ hφ (𝟙 _) (θ := q.comp (FreeGroup.lift ε))
        (c.comap (FreeGroup.lift ε)) :=
  Iff.rfl

/-- Whether a crossed cocycle of `Γ` is polystable depends only on its values and on the action of
`Γ` on `Spec H`, and not on the monoid `Q` through which `Γ` acts. -/
theorem isPolystable_congr {Q' : Type*} [Monoid Q'] {φ' : ∀ R, Q' →* MulAut (𝐏[k, H].obj R)}
    {hφ' : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q') (n : 𝐏[k, H].obj R),
      𝐏[k, H].map f (φ' R q n) = φ' T q (𝐏[k, H].map f n)}
    {q' : Γ →* Q'} (h : ∀ R, (φ R).comp q = (φ' R).comp q')
    {c' : CrossedCocycle ((φ' (.of k k)).comp q')} (hc : ∀ γ, c γ = c' γ) :
    IsPolystable φ hφ c ↔ IsPolystable φ' hφ' c' :=
  forall₂_congr fun _ _ ↦ exists₃_congr fun _ ε _ ↦ and_congr_right' <|
    hasClosedGaugeOrbit_congr (fun R ↦ by rw [← MonoidHom.comp_assoc, h, MonoidHom.comp_assoc])
      fun w ↦ by rw [CrossedCocycle.comap_apply, CrossedCocycle.comap_apply, hc]

/-- A gauge transform of a crossed cocycle is polystable exactly when the crossed cocycle is. -/
@[simp]
theorem _root_.WithConv.isPolystable_smul_iff (g : 𝐏[k, H].obj (.of k k)) :
    IsPolystable φ hφ (g • c) ↔ IsPolystable φ hφ c := by
  refine forall₂_congr fun n δ ↦ exists₃_congr fun m ε t ↦ and_congr_right' ?_
  rw [CrossedCocycle.comap_smul]
  -- The component of the identity `𝟙 _` at `k` sends each point to itself, by definition.
  exact hasClosedGaugeOrbit_smul_iff 𝐏[k, H] φ hφ (𝟙 _) (θ := q.comp (FreeGroup.lift ε)) g

/-- The restriction of a crossed cocycle along a surjective homomorphism of groups is polystable
exactly when the crossed cocycle is. -/
theorem _root_.Function.Surjective.isPolystable_comap_iff {Δ : Type*} [Group Δ] {f : Δ →* Γ}
    (hf : Function.Surjective f) :
    IsPolystable φ hφ (q := q.comp f) (c.comap f) ↔ IsPolystable φ hφ c := by
  refine ⟨fun h n δ ↦ ?_, fun h n δ ↦ ?_⟩
  · choose σ hσ using fun i ↦ hf (δ i)
    obtain ⟨m, ε, t, ht, hε⟩ := h n σ
    have hlift : f.comp (FreeGroup.lift ε) = FreeGroup.lift (f ∘ ε) :=
      FreeGroup.ext_hom _ _ fun i ↦ by simp
    refine ⟨m, f ∘ ε, t, by rw [Function.comp_assoc, ht]; exact funext hσ, ?_⟩
    refine (hasClosedGaugeOrbit_congr (hφ := hφ)
      (fun R ↦ congrArg (fun g ↦ (φ R).comp (q.comp g)) hlift) fun w ↦ ?_).1 hε
    simpa using congrArg (c ·) (DFunLike.congr_fun hlift w)
  · obtain ⟨m, ε, t, ht, hε⟩ := h n (f ∘ δ)
    choose σ hσ using fun i ↦ hf (ε i)
    -- The image of the tuple `(σ, δ)` in `Γ` has the same entries as `ε`.
    have hu : Function.Surjective (Fin.append id t) := fun i ↦ ⟨Fin.castAdd n i, by simp⟩
    have hlift : f.comp (FreeGroup.lift (Fin.append σ δ)) =
        (FreeGroup.lift ε).comp (FreeGroup.map (Fin.append id t)) :=
      FreeGroup.ext_hom _ _ (Fin.addCases (by simp [hσ]) fun i ↦ by
        simpa using (congrFun ht i).symm)
    refine ⟨m + n, Fin.append σ δ, Fin.natAdd m, funext (Fin.append_right σ δ), ?_⟩
    refine (hasClosedGaugeOrbit_congr
      (fun R ↦ congrArg (fun g ↦ (φ R).comp (q.comp g)) hlift) fun w ↦ ?_).2
        (((FreeGroup.map_surjective hu).hasClosedGaugeOrbit_comap_iff (hφ := hφ) (ν := 𝟙 _)
          (θ := q.comp (FreeGroup.lift ε)) (c := c.comap (FreeGroup.lift ε))).2 hε)
    simpa using congrArg (c ·) (DFunLike.congr_fun hlift w)

/-- Let `H` be Noetherian. For a polystable crossed cocycle `c` there is a tuple `δ` such that the
orbit of `c ∘ δ` is closed, and such that `δ` determines the stabilizer of `c`: each gauge
transformation over a commutative `k`-algebra that fixes the values of `c` at `δ` fixes `c`. Here
`k` can be an arbitrary ring. Over an algebraically closed field and for `H` of finite type,
`isPolystable_iff_exists_hasClosedGaugeOrbit_and_forall_smul_eq` is a converse, which uses only
rational gauge transformations. -/
theorem IsPolystable.exists_hasClosedGaugeOrbit_and_determinesStabilizer [IsNoetherianRing H]
    (hc : IsPolystable φ hφ c) :
    ∃ (n : ℕ) (δ : Fin n → Γ),
      HasClosedGaugeOrbit 𝐏[k, H] φ hφ (𝟙 _) (θ := q.comp (FreeGroup.lift δ))
        (c.comap (FreeGroup.lift δ)) ∧
      DeterminesStabilizer 𝐏[k, H] (fun R ↦ (φ R).comp q) (fun _ _ f γ n ↦ hφ f (q γ) n) c
        (Set.range δ) :=
  crossedCocycleFunctor.exists_hasClosedGaugeOrbit_and_determinesStabilizer c
    (isPolystable_iff.1 hc)

/-- **Polystability for finitely generated groups.** A crossed cocycle of
a finitely generated group is polystable if and only if its gauge orbit is closed. -/
theorem isPolystable_iff_hasClosedGaugeOrbit [Group.FG Γ] :
    IsPolystable φ hφ c ↔ HasClosedGaugeOrbit 𝐏[k, H] φ hφ (𝟙 _) c := by
  have key {m : ℕ} (ε : Fin m → Γ) (hε : Subgroup.closure (Set.range ε) = ⊤) :=
    (FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hε).hasClosedGaugeOrbit_comap_iff
      (hφ := hφ) (ν := 𝟙 _) (c := c)
  obtain ⟨n, σ, hσ⟩ := Group.fg_iff_exists_fin_generating_family.1 ‹Group.FG Γ›
  refine ⟨fun h ↦ ?_, fun h m δ ↦ ?_⟩
  · obtain ⟨m, ε, t, rfl, hε⟩ := h n σ
    exact (key ε (top_le_iff.1 (hσ.ge.trans
      (Subgroup.closure_mono (Set.range_comp_subset_range t ε))))).1 hε
  · refine ⟨n + m, Fin.append σ δ, Fin.natAdd n, funext (Fin.append_right σ δ), (key _ ?_).2 h⟩
    have hr : Set.range σ ⊆ Set.range (Fin.append σ δ) := by
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd m i, Fin.append_left σ δ i⟩
    exact top_le_iff.1 (hσ.ge.trans (Subgroup.closure_mono hr))

end CommRing

section Field

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Monoid Q]
  {φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q n) = φ T q (𝐏[k, H].map f n)}
  {Γ : Type w} [Group Γ] {q : Γ →* Q} {c : CrossedCocycle ((φ (.of k k)).comp q)}

/-- **Polystability from one tuple.** Let `Spec H` be of finite type over an algebraically closed
field. A crossed cocycle `c` is polystable if and only if there is a tuple `δ` such that the orbit
of the tuple `c ∘ δ` is closed, and such that each rational gauge transformation that fixes the
values of `c` at `δ` fixes `c`. -/
theorem isPolystable_iff_exists_hasClosedGaugeOrbit_and_forall_smul_eq : IsPolystable φ hφ c ↔
    ∃ (n : ℕ) (δ : Fin n → Γ),
      HasClosedGaugeOrbit 𝐏[k, H] φ hφ (𝟙 _) (θ := q.comp (FreeGroup.lift δ))
        (c.comap (FreeGroup.lift δ)) ∧
      ∀ g : 𝐏[k, H].obj (.of k k), (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  refine ⟨fun hc ↦ ?_, fun ⟨n, δ, hδ, hstab⟩ m ε ↦ ?_⟩
  · obtain ⟨n, δ, hδ, hstab⟩ := hc.exists_hasClosedGaugeOrbit_and_determinesStabilizer
    exact ⟨n, δ, hδ, fun g hg ↦ hstab.smul_eq (Set.forall_mem_range.2 hg)⟩
  · have h := hδ.comapOfEq_lift hstab (ε := Fin.append δ ε) (t := Fin.castAdd m)
      (funext (Fin.append_left δ ε)) rfl
    rw [CrossedCocycle.comapOfEq_rfl] at h
    exact ⟨n + m, Fin.append δ ε, Fin.natAdd n, funext (Fin.append_right δ ε), h⟩

end Field

end TauCeti.crossedCocycleFunctor
