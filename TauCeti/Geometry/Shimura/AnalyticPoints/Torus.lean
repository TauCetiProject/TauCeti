/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Component
public import TauCeti.Geometry.Shimura.ShimuraData.Torus
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange

/-!
# Analytic points of a Shimura datum with one point

Let `(G, X)` be a pure Shimura datum whose conjugacy class `X` is a single point. Then
`Sh_K(G, X)` is the set of double cosets `G(ℚ)\G(𝔸_f)/K`, and it is discrete when `K` is open. This
applies to the datum `(T, {h})` of a rational torus `T`, for which it reads
`Sh_K(T, {h}) = T(ℚ)\T(𝔸_f)/K`. The quotient by `T(ℚ)` remains, although `T(ℚ)` acts trivially on
the point `h`.

If the group `G` is trivial, for example if `(G, X)` is the adjoint datum of a torus datum, then
`Sh_K(G, X)` is a single point.

## Main declarations

* `TauCeti.Shimura.AnalyticPoints.equivDoubleCosets`: the bijection
  `Sh_K(G, X) ≃ G(ℚ)\G(𝔸_f)/K` when `X` has one point.
* `TauCeti.Shimura.AnalyticPoints.discreteTopology_of_subsingleton`: the space is then discrete for
  open `K`.
* `TauCeti.Shimura.AnalyticPoints.nonempty_unique_of_augmentation_eq_bot`: the case of the trivial
  group.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5,
  "Zero-dimensional Shimura varieties", p. 62.
-/

public section

open CategoryTheory

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura

noncomputable section

namespace AnalyticPoints

variable {D : PureDatum}

section Subsingleton

variable [Subsingleton D.Point] (K : Subgroup D.FiniteAdelicPoints)

/-- When `X` is a single point, `Sh_K(G, X)` is the set of double cosets `G(ℚ)\G(𝔸_f)/K`. -/
def equivDoubleCosets : AnalyticPoints D K ≃ DoubleCosets D K :=
  .ofBijective doubleCoset
    ⟨fun s t h ↦ by
      cases s with | mk x a
      cases t with | mk y b
      rw [doubleCoset_mk, doubleCoset_mk, DoubleCoset.eq] at h
      obtain ⟨_, ⟨q, rfl⟩, k, hk, rfl⟩ := h
      exact mk_eq_mk_iff.2 ⟨q, k, hk, Subsingleton.elim _ _, rfl⟩,
    doubleCoset_surjective⟩

/-- The bijection with the double cosets sends `[x, a]_K` to the double coset of `a`. -/
@[simp]
theorem equivDoubleCosets_mk (x : D.Point) (a : D.FiniteAdelicPoints) :
    equivDoubleCosets K (mk K x a) =
      DoubleCoset.mk (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).range K a :=
  doubleCoset_mk x a

/-- The double coset of `a` corresponds to `[x, a]_K`, where `x` is the point of `X`. Not `@[simp]`:
the left-hand side does not determine the term `x`. -/
theorem equivDoubleCosets_symm_mk (x : D.Point) (a : D.FiniteAdelicPoints) :
    (equivDoubleCosets K).symm
        (DoubleCoset.mk (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).range K a) = mk K x a :=
  (Equiv.symm_apply_eq _).2 (equivDoubleCosets_mk K x a).symm

/-- When `X` is a single point and `K` is open, `Sh_K(G, X)` is discrete. -/
theorem discreteTopology_of_subsingleton {K : Subgroup D.FiniteAdelicPoints}
    (hK : IsOpen (K : Set D.FiniteAdelicPoints)) : DiscreteTopology (AnalyticPoints D K) :=
  let _ : TopologicalSpace (DoubleCosets D K) := ⊥
  have : DiscreteTopology (DoubleCosets D K) := ⟨rfl⟩
  .of_continuous_injective (isLocallyConstant_doubleCoset hK).continuous
    (equivDoubleCosets K).injective

end Subsingleton

-- The analytic points of a torus datum are `T(ℚ)\T(𝔸_f)/K`.
example (T : TorusCommHopfAlgCat ℚ)
    (h : CommHopfAlgCat.baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)
    (K : Subgroup (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    AnalyticPoints (PureDatum.ofTorus T h) K ≃ DoubleCosets (PureDatum.ofTorus T h) K :=
  equivDoubleCosets K

/-! ### The trivial group -/

/-- If `G` is the trivial group, then `X` is a single point. -/
theorem _root_.TauCeti.Shimura.PureDatum.subsingleton_point_of_augmentation_eq_bot
    (hD : HopfIdeal.augmentation ℚ D.G.obj.obj = ⊥) : Subsingleton D.Point :=
  ⟨fun x y ↦ Subtype.ext <| CommHopfAlgCat.hom_ext <| BialgHom.coe_toAlgHom_injective <|
    AlgHom.ext_of_augmentation_eq_bot _ _ <| by
      rw [← CommHopfAlgCat.baseChangeHopfIdeal_augmentation, hD,
        CommHopfAlgCat.baseChangeHopfIdeal_bot]⟩

/-- **The analytic points of the trivial group.** If `G` is the trivial group, then `Sh_K(G, X)` is
a single point. -/
theorem nonempty_unique_of_augmentation_eq_bot (hD : HopfIdeal.augmentation ℚ D.G.obj.obj = ⊥)
    (K : Subgroup D.FiniteAdelicPoints) : Nonempty (Unique (AnalyticPoints D K)) := by
  have := PureDatum.subsingleton_point_of_augmentation_eq_bot hD
  have : Subsingleton D.FiniteAdelicPoints :=
    ⟨fun a b ↦ WithConv.ext (AlgHom.ext_of_augmentation_eq_bot a.ofConv b.ofConv hD)⟩
  refine ⟨⟨⟨mk K (Classical.arbitrary D.Point) 1⟩, fun s ↦ ?_⟩⟩
  cases s
  exact congrArg₂ (mk K) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end AnalyticPoints

end

end TauCeti.Shimura
