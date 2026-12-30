/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Cohomology.FieldTower
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# The degree of a vector bundle on the fibres of a family

Let `g : Z ⟶ S` be a morphism of schemes, for instance a family of curves, and `E` a vector bundle
of rank `r` on `Z`. For a point `s` of `S`, `FixedRank.fiberDegree g E s` is the degree over `κ(s)`
of the restriction of `E` to the fibre `Z_s`.

If `g` is quasi-compact and quasi-separated, for instance proper, the fibre degree commutes with
every base change `S' ⟶ S`: at a point `s'` it is the degree at the image of `s'`, since the degree
does not change under extension of the ground field. In particular the Frobenius twist
`(Frob_S × id_X)^* E` of a vector bundle on `S × X`, for schemes `S` and `X` over a finite field,
has the same degrees as `E` on the fibres `s × X`. In a proper flat family of curves over a
locally Noetherian base it is a locally constant function on the base.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.fiberDegree`: the degree on a fibre;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.fiberDegree_pullback_of_isPullback`:
  compatibility with base change;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.fiberDegree_frobeniusTwist`: the
  Frobenius twist does not change the degree on the fibres over `S`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.fiberDegree_eq_vectorBundleDegree`:
  over a field it is the degree;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isLocallyConstant_fiberDegree`: local
  constancy in proper flat families of curves.

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ)
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open Scheme.Modules (eulerCharBelow_congr)

noncomputable section

variable {Z Z' S S' : Scheme.{u}} {r : ℕ}

/-- The degree over `κ(s)` of the restriction of a vector bundle `E` of rank `r` on `Z` to the
fibre of `g : Z ⟶ S` over the point `s`. Like `vectorBundleDegree` it is formed without hypotheses
on the fibre, and it has its usual meaning if the fibre is proper of dimension at most one. -/
def fiberDegree (g : Z ⟶ S) (E : FixedRank Z r) (s : S) : ℤ :=
  letI := g.fiberOverSpecResidueField s
  vectorBundleDegree (S.residueField s) ((pullback (g.fiberι s)).obj E)

/-- The defining formula of the degree on a fibre. -/
theorem fiberDegree_def (g : Z ⟶ S) (E : FixedRank Z r) (s : S) :
    fiberDegree g E s =
      letI := g.fiberOverSpecResidueField s
      vectorBundleDegree (S.residueField s) ((pullback (g.fiberι s)).obj E) :=
  (rfl)

/-- Isomorphic vector bundles have the same degree on every fibre. -/
theorem fiberDegree_congr (g : Z ⟶ S) {E F : FixedRank Z r} (e : E.obj ≅ F.obj) (s : S) :
    fiberDegree g E s = fiberDegree g F s := by
  let _ := g.fiberOverSpecResidueField s
  rw [fiberDegree_def, fiberDegree_def]
  -- The vector bundle underlying `(pullback _).obj E` is the pullback of `E.obj` by definition
  -- (`pullback_obj_obj`).
  exact vectorBundleDegree_congr _ ((ObjectProperty.ι _).mapIso
    ((FiniteLocallyFreeSheaf.pullback (g.fiberι s)).mapIso e))

/-- The trivial bundle has degree zero on every fibre. -/
@[simp]
theorem fiberDegree_free (g : Z ⟶ S) (s : S) : fiberDegree g (free Z r) s = 0 := by
  let _ := g.fiberOverSpecResidueField s
  rw [fiberDegree_def]
  exact (vectorBundleDegree_congr _ ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso
    (pullbackFreeIso r (g.fiberι s)))).trans (vectorBundleDegree_free _ _ r)

/-- **The degree on fibres commutes with base change.** For a pullback square of a quasi-compact and
quasi-separated morphism `g : Z ⟶ S` along `φ : S' ⟶ S` with projection `h : Z' ⟶ Z`, the degree of
`h^* E` on the fibre over `s'` is the degree of `E` on the fibre over `φ s'`. -/
theorem fiberDegree_pullback_of_isPullback {g : Z ⟶ S} {g' : Z' ⟶ S'} {φ : S' ⟶ S} {h : Z' ⟶ Z}
    (H : IsPullback h g' g φ) [QuasiCompact g] [QuasiSeparated g] (E : FixedRank Z r) (s' : S') :
    fiberDegree g' ((pullback h).obj E) s' = fiberDegree g E (φ s') := by
  let _ := g.fiberOverSpecResidueField (φ s')
  let _ := g'.fiberOverSpecResidueField s'
  let _ : Algebra (S.residueField (φ s')) (S'.residueField s') :=
    (φ.residueFieldMap s').hom.toAlgebra
  have : CompactSpace (g.fiber (φ s')) :=
    QuasiCompact.compactSpace_of_compactSpace (g.fiberToSpecResidueField (φ s'))
  have : QuasiSeparatedSpace (g.fiber (φ s')) :=
    quasiSeparatedSpace_of_quasiSeparated (g.fiberToSpecResidueField (φ s'))
  let m : g'.fiber s' ⟶ g.fiber (φ s') :=
    pullback.map g' (S'.fromSpecResidueField s') g (S.fromSpecResidueField (φ s')) h
      (Spec.map (φ.residueFieldMap s')) φ H.w.symm (by simp)
  have hm : m ≫ g.fiberι (φ s') = g'.fiberι s' ≫ h := pullback.lift_fst _ _ _
  have key := vectorBundleDegree_baseChange (k := S.residueField (φ s'))
    (K := S'.residueField s') (g := m)
    (isPullback_fiberToSpecResidueField_of_isPullback H s') ((pullback (g.fiberι (φ s'))).obj E)
  rw [fiberDegree_def, fiberDegree_def, ← key, ← vectorBundleDegree_pullback_comp,
    ← vectorBundleDegree_pullback_comp, hm]

/-- **The Frobenius twist preserves the degree on fibres.** For a vector bundle `E` on `S × X`, the
degree of `(Frob_S × id_X)^* E` on `s × X` is that of `E`, since `Frob_S` fixes the point `s` and
the degree does not change under extension of the ground field. -/
@[simp]
theorem fiberDegree_frobeniusTwist {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {a : ℕ} {ha : Nat.card k = p ^ a} {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [QuasiCompact f]
    [QuasiSeparated f] {T : Over (Spec (.of k))} (E : FixedRank (Limits.pullback T.hom f) r)
    (s : T.left) :
    fiberDegree (Limits.pullback.fst T.hom f)
        ((pullback (partialFrobenius (IsPullback.of_hasPullback T.hom f).flip ha)).obj E) s =
      fiberDegree (Limits.pullback.fst T.hom f) E s := by
  rw [partialFrobenius_eq_baseChangeMap,
    fiberDegree_pullback_of_isPullback (isPullback_baseChangeMap f _),
    qPowerFrobeniusOver_left, qPowerFrobenius_eq_iterated, iterateFrobenius_apply]

/-- **Over a field the degree on the fibre is the degree.** -/
@[simp]
theorem fiberDegree_eq_vectorBundleDegree (k : Type u) [Field k] [Z.Over (Spec (.of k))]
    (E : FixedRank Z r) (s : Spec (.of k)) :
    fiberDegree (Z ↘ Spec (.of k)) E s = vectorBundleDegree k E := by
  let q := Z ↘ Spec (.of k)
  let i := (Spec (.of k)).fromSpecResidueField s
  let _ := q.fiberOverSpecResidueField s
  let _ : (q.fiber s).Over (Spec (.of k)) := ⟨q.fiberι s ≫ q⟩
  have : (q.fiberι s).IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsIso (q.fiberι s) := inferInstanceAs (IsIso (pullback.fst q i))
  let _ : Algebra k ((Spec (.of k)).residueField s) := (Spec.preimage i).hom.toAlgebra
  have hi : Spec.map (CommRingCat.ofHom (algebraMap k ((Spec (.of k)).residueField s))) = i :=
    Spec.map_preimage i
  -- The point `s` is all of `Spec k`, so its residue field is `k`.
  have h₁ : Module.finrank k ((Spec (.of k)).residueField s) = 1 := by
    have hb : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k ((Spec (.of k)).residueField s)))) :=
      hi ▸ inferInstance
    exact (AlgEquiv.ofBijective (Algebra.ofId k ((Spec (.of k)).residueField s))
      (isIso_SpecMap_iff.mp hb)).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self k)
  have hq : q.fiberToSpecResidueField s ≫
      Spec.map (CommRingCat.ofHom (algebraMap k ((Spec (.of k)).residueField s))) =
        q.fiberι s ≫ q :=
    (congrArg _ hi).trans (IsPullback.of_hasPullback q i).w.symm
  have key (M : Z.Modules) : Scheme.Modules.eulerCharBelow ((Spec (.of k)).residueField s)
      (q.fiber s) ((Scheme.Modules.pullback (q.fiberι s)).obj M) 2 =
        Scheme.Modules.eulerCharBelow k Z M 2 := by
    rw [← (q.fiberι s).eulerCharBelow_pullback_of_isIso k M 2,
      Scheme.Modules.eulerCharBelow_eq_finrank_mul (k := k) (κ := (Spec (.of k)).residueField s) hq,
      h₁, Nat.cast_one, one_mul]
  rw [fiberDegree_def, vectorBundleDegree_def, vectorBundleDegree_def, pullback_obj_obj,
    FiniteLocallyFreeSheaf.pullback_obj_obj,
    ← eulerCharBelow_congr _ (InvertibleSheaf.pullbackTrivialObjIso (q.fiberι s)) 2, key, key]

/-- **The degree is locally constant in proper flat families of curves.** Let `g : Z ⟶ S` be proper
and flat of relative dimension at most one over a locally Noetherian scheme. Then the degree of a
vector bundle on the fibre over `s` is a locally constant function of `s`. -/
theorem isLocallyConstant_fiberDegree (g : Z ⟶ S) [IsLocallyNoetherian S] [IsProper g] [Flat g]
    [RelativeDimensionLE 1 g] (E : FixedRank Z r) : IsLocallyConstant (fiberDegree g E) := by
  have key (M : FiniteLocallyFreeSheaf Z) := g.isLocallyConstant_eulerCharBelow_fiber M.obj
    (fun z ↦ M.obj.flat_stalk_over_target g z) 2 fun s m hm ↦ by
      -- The fibre is a proper scheme of dimension at most one over `κ(s)`.
      have : IsProper (g.fiberToSpecResidueField s) := inferInstanceAs (IsProper (pullback.snd _ _))
      have : IsNoetherian (g.fiber s) := isNoetherian_of_finiteType (g.fiberToSpecResidueField s)
      have : (g.fiber s).IsSeparated := .of_isSeparated (g.fiberToSpecResidueField s)
      exact Scheme.Modules.subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one _
        (RelativeDimensionLE.topologicalKrullDim_fiber_le s) m hm
  convert (key E.obj).sub ((IsLocallyConstant.const (r : ℤ)).mul
    (key ((InvertibleSheaf.toFiniteLocallyFree Z).obj (InvertibleSheaf.trivial Z)))) using 1
  funext s
  let _ := g.fiberOverSpecResidueField s
  rw [fiberDegree_def, vectorBundleDegree_def, pullback_obj_obj,
    FiniteLocallyFreeSheaf.pullback_obj_obj,
    ← eulerCharBelow_congr _ (InvertibleSheaf.pullbackTrivialObjIso (g.fiberι s)) 2]
  simp only [Pi.sub_apply, Pi.mul_apply, Function.const_apply, ObjectProperty.ιOfLE_obj_obj]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
