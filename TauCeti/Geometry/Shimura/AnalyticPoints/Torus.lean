/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.Torus
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.MultiplicativeType
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.ClassSet

/-!
# Analytic points of a Shimura datum with one point

Let `(G, X)` be a pure Shimura datum whose conjugacy class `X` is a single point. Then
`Sh_K(G, X)` is the set of double cosets `G(ℚ)\G(𝔸_f)/K`
(`TauCeti.AdelicPoints.LocallySymmetricSpace.equivClassSet`), and it is discrete when `K` is open
(`TauCeti.AdelicPoints.LocallySymmetricSpace.discreteTopology_of_subsingleton`). This applies to
the datum `(T, {h})` of a rational torus `T`, for which it reads
`Sh_K(T, {h}) = T(ℚ)\T(𝔸_f)/K`. The quotient by `T(ℚ)` remains, although `T(ℚ)` acts trivially on
the point `h`. If `G` is a torus and `K` is open, then `Sh_K(G, X)` is finite, by the finiteness of
the class number of a torus. So `Sh_K(T, {h})` is a finite discrete space.

If `G` is commutative, for example a torus, then `X` is a single point and `G(𝔸_f)` acts on
`Sh_K(G, X)` by translations (`TauCeti.AdelicPoints.LocallySymmetricSpace.translationHom`). The
kernel of this action is `G(ℚ) K`. For open `K` it contains the closure of `G(ℚ)`.

If the group `G` is trivial, for example if `(G, X)` is the adjoint datum of a torus datum, then
`Sh_K(G, X)` is a single point.

## Main declarations

* `TauCeti.Shimura.AnalyticPoints.finite_of_torus`: if `G` is a torus, the space is finite for open
  `K`.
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

open AdelicPoints (LocallySymmetricSpace)

noncomputable section

namespace AnalyticPoints

variable {D : PureDatum}

-- The analytic points of a torus datum are `T(ℚ)\T(𝔸_f)/K`.
example (T : TorusCommHopfAlgCat ℚ)
    (h : CommHopfAlgCat.baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)
    (K : Subgroup (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    AnalyticPoints (PureDatum.ofTorus T h) K ≃ AdelicPoints.ClassSet K :=
  LocallySymmetricSpace.equivClassSet _ K

/-- **The zero-dimensional Shimura varieties of a torus are finite.** If `G` is a torus and `K` is
an open subgroup of `G(𝔸_f)`, then `Sh_K(G, X)` is finite. -/
theorem finite_of_torus (hD : torusCommHopfAlgProperty ℚ D.G.obj)
    {K : Subgroup D.FiniteAdelicPoints} (hK : IsOpen (K : Set D.FiniteAdelicPoints)) :
    Finite (AnalyticPoints D K) :=
  have := hD.isCocomm
  have : Finite (AdelicPoints.ClassSet K) :=
    AdelicPoints.finite_doubleCosetQuotient_finiteDiagonal ℤ (hD.multiplicativeType _ _) hK
  .of_injective _ LocallySymmetricSpace.toClassSet_injective

/-- The Shimura variety of a torus datum is finite at every level. -/
instance (T : TorusCommHopfAlgCat ℚ)
    (h : CommHopfAlgCat.baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)
    (K : (PureDatum.ofTorus T h).Level) :
    Finite (AnalyticPoints (PureDatum.ofTorus T h) K.toSubgroup) :=
  finite_of_torus T.property K.isOpen

-- The analytic points of a torus datum at an open level form a finite set.
example (T : TorusCommHopfAlgCat ℚ)
    (h : CommHopfAlgCat.baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)
    {K : Subgroup (PureDatum.ofTorus T h).FiniteAdelicPoints}
    (hK : IsOpen (K : Set (PureDatum.ofTorus T h).FiniteAdelicPoints)) :
    Finite (AnalyticPoints (PureDatum.ofTorus T h) K) :=
  finite_of_torus T.property hK

/-! ### The trivial group -/

/-- **The analytic points of the trivial group.** If `G` is the trivial group, then `Sh_K(G, X)` is
a single point. -/
theorem nonempty_unique_of_augmentation_eq_bot (hD : HopfIdeal.augmentation ℚ D.G.obj.obj = ⊥)
    (K : Subgroup D.FiniteAdelicPoints) : Nonempty (Unique (AnalyticPoints D K)) := by
  have := PureDatum.subsingleton_point_of_augmentation_eq_bot hD
  have : Subsingleton D.FiniteAdelicPoints :=
    AlgHom.subsingleton_withConv_of_augmentation_eq_bot hD
  refine ⟨⟨⟨LocallySymmetricSpace.mk K (Classical.arbitrary D.Point) 1⟩, fun s ↦ ?_⟩⟩
  cases s using LocallySymmetricSpace.ind
  exact congrArg₂ (LocallySymmetricSpace.mk K) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end AnalyticPoints

end

end TauCeti.Shimura
