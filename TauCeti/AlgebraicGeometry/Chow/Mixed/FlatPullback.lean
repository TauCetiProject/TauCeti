/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.Chow.Mixed.Pushforward
import TauCeti.AlgebraicGeometry.AlgebraicCycle.BaseChange
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Scheme.Basic

/-!
# Flat pullback of mixed cycles

Let `f : Y ⟶ X` be a morphism of pure relative dimension `e` between schemes locally of finite type
over a field. Pulling back cycles along the maps `Y × □ⁿ × Δᵐ ⟶ X × □ⁿ × Δᵐ` induced by `f` sends
mixed cycles in dimension grading `j` to mixed cycles in dimension grading `j + e`, in every
bidegree (`Chow.mixedCyclesPullback`). For an open immersion this is the restriction of cycles. As
for cubical cycles, flatness is not needed to define the map, but it enters in the functoriality and
in the compatibility with faces.

To avoid casts between the groups in the dimension gradings `(j + e) + m` and `(j + m) + e`, the
target grading is an integer `j'` with a proof of `j + e = j'`.

The construction is adapted from those for cubical and simplicial cycles in
`TauCeti.AlgebraicGeometry.Chow.Cubical.FlatPullback` and
`TauCeti.AlgebraicGeometry.Chow.Simplicial.FlatPullback`.

## Main declarations

* `Chow.IsAdmissibleMixedSupport.preimage_of_relativeDimensionLE`: the inverse image of an
  admissible support is admissible.
* `Chow.mixedCyclesPullback`: the pullback of mixed cycles, with `Chow.mixedCyclesPullback_id` and
  `Chow.mixedCyclesPullback_comp`.
* `Chow.cubicalFace_mixedCyclesPullback` and `Chow.cubicalCyclesDegen_mixedCyclesPullback`:
  compatibility with the faces and the degeneracies of the cube.
* `Chow.mixedCyclesPullback_mixedSimplexFace` and `Chow.mixedCyclesPullback_mixedSimplexDegen`:
  compatibility with the faces and the degeneracies of the simplex.
* `Chow.mixedCyclesMap_mixedCyclesPullback_of_isPullback`: base change, the pullback commutes with
  the pushforward in cartesian squares.
* `Chow.mixedCyclesMap_mixedCyclesPullback_of_finrank_eq`: for `f` finite and flat of constant
  degree `d`, pulling back and pushing forward is multiplication by `d`.

## References

* J. I. Burgos Gil, E. Feliu and Y. Takeda,
  [*On Goncharov's regulator and higher arithmetic Chow groups*](https://arxiv.org/abs/0909.5296),
  §6.4.
* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304, Proposition 1.3.
* W. Fulton, *Intersection Theory*, 2nd ed., §1.7.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X Y Z : Scheme.{u}} {j j' j'' : ℤ} {n m : ℕ}

/-- The inverse image of an admissible support under a morphism of bases of relative dimension at
most `e` is admissible in the dimension grading shifted by `e`. -/
lemma IsAdmissibleMixedSupport.preimage_of_relativeDimensionLE [IsLocallyNoetherian Y]
    {W : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))}
    (hW : IsAdmissibleMixedSupport X j n m W) (f : Y ⟶ X) [LocallyOfFiniteType f] (e : ℕ)
    [RelativeDimensionLE e f] :
    IsAdmissibleMixedSupport Y (j + e) n m (AffineSpace.map _ (AffineSpace.map _ f) ⁻¹' W) := by
  refine isAdmissibleMixedSupport_iff.mpr fun l φ ↦ ?_
  have : IsLocallyNoetherian 𝔸(ULift.{u} (Fin l); Y) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin l); Y) ↘ Y)
  rw [Scheme.Hom.preimage_preimage_eq_of_comp_eq
    (isPullback_map_of_isPullback _ (isPullback_map_simplexMap φ f)).w.symm, add_right_comm]
  exact (isAdmissibleMixedSupport_iff.mp hW φ).preimage_of_relativeDimensionLE
    (AffineSpace.map _ f) e

section OverField

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- The **pullback of mixed cycles** along a morphism `f : Y ⟶ X` of pure relative dimension `e`
between schemes locally of finite type over a field `k`, from dimension grading `j` to `j' = j + e`.
It is the pullback of cycles along the map `Y × □ⁿ × Δᵐ ⟶ X × □ⁿ × Δᵐ` induced by `f`. For `f` flat
this is the flat pullback. -/
def mixedCyclesPullback (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (h : j + e = j') (n m : ℕ) :
    mixedCycles X j n m →+ mixedCycles Y j' n m :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  haveI := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  mixedCyclesCodRestrict ((AlgebraicCycle.pullback (AffineSpace.map _ (AffineSpace.map _ f))).comp
      ((cubicalCycles _ (j + m) n).subtype.comp (mixedCycles X j n m).subtype.toAddMonoidHom))
    fun α y hy ↦ by
      subst h
      rw [add_right_comm j, add_right_comm (j + m)]
      exact mem_pointsOfDimension_and_closure_of_mem_support_pullback _
        (fun _ ↦ height_eq_height_add_of_isFiberGenericPoint k _ e)
        (fun _ _ hZ h ↦ (hZ.preimage_of_relativeDimensionLE f e).mono h)
        (fun _ ↦ mem_pointsOfDimension_and_closure_of_mem_support_mixedCycles α) hy

variable {k}

/-- Forgetting admissibility, the pullback of mixed cycles is the pullback of cycles. -/
@[simp]
lemma coe_mixedCyclesPullback
    [IsLocallyNoetherian 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); Y))] (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j')
    (α : mixedCycles X j n m) :
    ((mixedCyclesPullback k f e h n m α).val : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.pullback (AffineSpace.map _ (AffineSpace.map _ f)) α.val.val :=
  coe_mixedCyclesCodRestrict_apply _ _ α

/-- The coefficient of a pullback of mixed cycles at a point `y` is the coefficient at the image of
`y` times the multiplicity. -/
@[simp]
lemma mixedCyclesPullback_apply (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (h : j + e = j') (α : mixedCycles X j n m)
    (y : 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); Y))) :
    ((mixedCyclesPullback k f e h n m α).val : AlgebraicCycle _ ℤ) y =
      (α.val : AlgebraicCycle _ ℤ) (AffineSpace.map _ (AffineSpace.map _ f) y) *
        AlgebraicCycle.pullbackMultiplicity (AffineSpace.map _ (AffineSpace.map _ f)) y := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  rw [coe_mixedCyclesPullback, AlgebraicCycle.pullback_apply]

/-- Pulling back mixed cycles along the identity does nothing. -/
@[simp]
lemma mixedCyclesPullback_id :
    mixedCyclesPullback k (𝟙 X) 0 (add_zero j) n m = AddMonoidHom.id _ := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  ext1 α
  apply mixedCycles_ext
  rw [coe_mixedCyclesPullback]
  simp only [AffineSpace.map_id, AlgebraicCycle.pullback_id, AddMonoidHom.id_apply]

/-- Pullback of mixed cycles is functorial along flat morphisms: for `f : Y ⟶ X` flat of pure
relative dimension `e`, `g : X ⟶ Z` of pure relative dimension `e'` and `f ≫ g` of pure relative
dimension `d` (necessarily `e + e'` when `Y` is nonempty), `(g ∘ f)^* = f^* g^*`. -/
lemma mixedCyclesPullback_comp [Z.Over (Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))] (g : X ⟶ Z) [g.IsOver (Spec (.of k))]
    (e e' d : ℕ) [PureRelativeDimension e f] [PureRelativeDimension e' g]
    [PureRelativeDimension d (f ≫ g)] (h : j + d = j'') (hg : j + e' = j') (hf : j' + e = j'') :
    mixedCyclesPullback k (f ≫ g) d h n m =
      (mixedCyclesPullback k f e hf n m).comp (mixedCyclesPullback k g e' hg n m) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  ext1 α
  apply mixedCycles_ext
  rw [AddMonoidHom.comp_apply, coe_mixedCyclesPullback, coe_mixedCyclesPullback,
    coe_mixedCyclesPullback, AffineSpace.map_comp, AffineSpace.map_comp,
    AlgebraicCycle.pullback_comp, AddMonoidHom.comp_apply]

variable (k) in
/-- **The faces of the cube commute with flat pullback** of mixed cycles. -/
theorem cubicalFace_mixedCyclesPullback [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f]
    (h : j + e = j') (i : Fin (n + 1)) (ε : Bool) (α : mixedCycles X j (n + 1) m) :
    cubicalFace k (j' + m) i ε (mixedCyclesPullback k f e h (n + 1) m α).val =
      (mixedCyclesPullback k f e h n m ⟨cubicalFace k (j + m) i ε α.val,
        cubicalFace_mem_mixedCycles k i ε α.property⟩).val := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  have w := map_cubeFace (n := n) i (if ε then 1 else 0) (AffineSpace.map (ULift.{u} (Fin m)) f)
  have he := map_appTop_cubeFaceEquation i (if ε then 1 else 0)
    (AffineSpace.map (ULift.{u} (Fin m)) f)
  rw [MonoidWithZeroHom.map_ite_one_zero] at w he
  apply Subtype.ext
  rw [coe_mixedCyclesPullback f e h ⟨_, _⟩]
  exact coe_cubicalFace_eq_pullback k e w.symm he (coe_mixedCyclesPullback f e h α)

variable (k) in
/-- **The degeneracies of the cube commute with pullback** of mixed cycles. -/
theorem cubicalCyclesDegen_mixedCyclesPullback [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f]
    (h : j + e = j') (i : Fin (n + 1)) (α : mixedCycles X j n m) :
    cubicalCyclesDegen (j' + m) i (mixedCyclesPullback k f e h n m α).val =
      (mixedCyclesPullback k f e h (n + 1) m ⟨cubicalCyclesDegen (j + m) i α.val,
        cubicalCyclesDegen_mem_mixedCycles i α.property⟩).val := by
  apply Subtype.ext
  rw [coe_cubicalCyclesDegen, coe_mixedCyclesPullback, coe_mixedCyclesPullback,
    coe_cubicalCyclesDegen]
  exact (AlgebraicCycle.pullback_pullback_of_isPullback (isPullback_map_cubeForget i _) _).symm

variable (k) in
/-- **The faces of the simplex commute with flat pullback** of mixed cycles. -/
theorem mixedCyclesPullback_mixedSimplexFace [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f]
    (h : j + e = j') (i : Fin (m + 2)) (α : mixedCycles X j n (m + 1)) :
    mixedCyclesPullback k f e h n m (mixedSimplexFace k j n i α) =
      mixedSimplexFace k j' n i (mixedCyclesPullback k f e h n (m + 1) α) := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  apply mixedCycles_ext
  rw [coe_mixedCyclesPullback, coe_mixedSimplexFace, coe_mixedSimplexFace, coe_mixedCyclesPullback,
    ← map_map_appTop_mixedSimplexCoord _ f]
  exact (principalRestriction_pullback_of_isPullback k e
    (isPullback_map_of_isPullback _ (isPullback_map_simplexMap i.succAbove f)).flip _ _).symm

variable (k) in
/-- **The degeneracies of the simplex commute with pullback** of mixed cycles. -/
theorem mixedCyclesPullback_mixedSimplexDegen [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f]
    (h : j + e = j') (i : Fin (m + 1)) (α : mixedCycles X j n m) :
    mixedCyclesPullback k f e h n (m + 1) (mixedSimplexDegen j n i α) =
      mixedSimplexDegen j' n i (mixedCyclesPullback k f e h n m α) := by
  apply mixedCycles_ext
  rw [coe_mixedCyclesPullback, coe_mixedSimplexDegen, coe_mixedSimplexDegen,
    coe_mixedCyclesPullback]
  exact AlgebraicCycle.pullback_pullback_of_isPullback
    (isPullback_map_of_isPullback _ (isPullback_map_cubeForget i f)) _

/-- **Pushforward of mixed cycles commutes with pullback.** For a cartesian square of schemes
locally of finite type over a field `k`, with `f' : W ⟶ Z` the base change of `f : Y ⟶ X`, of pure
relative dimension `e`, along a universally closed `g : Z ⟶ X` locally of finite type, and
`g' : W ⟶ Y`, the mixed cycles `g'_* (f'^* α)` and `f^* (g_* α)` agree. Universal closedness of `g'`
and the relative dimension of `f'` follow from the conditions on `g` and `f`; they are assumed
because the two operations are defined for morphisms with these properties. -/
theorem mixedCyclesMap_mixedCyclesPullback_of_isPullback {W : Scheme.{u}} [Z.Over (Spec (.of k))]
    [W.Over (Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] {g' : W ⟶ Y} {f' : W ⟶ Z} {f : Y ⟶ X} {g : Z ⟶ X}
    [f.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))] [LocallyOfFiniteType g]
    [UniversallyClosed g] [UniversallyClosed g'] (H : IsPullback g' f' f g) (e : ℕ)
    [PureRelativeDimension e f] [PureRelativeDimension e f'] (h : j + e = j')
    (α : mixedCycles Z j n m) :
    mixedCyclesMap g' j' n m (mixedCyclesPullback k f' e h n m α) =
      mixedCyclesPullback k f e h n m (mixedCyclesMap g j n m α) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  apply mixedCycles_ext
  rw [coe_mixedCyclesMap, coe_mixedCyclesPullback, coe_mixedCyclesPullback, coe_mixedCyclesMap]
  exact AlgebraicCycle.map_height_pullback_of_isPullback k
    (isPullback_map_of_isPullback _ (isPullback_map_of_isPullback _ H)) _

/-- **Pullback followed by pushforward is multiplication by the degree.** Let `f` be finite and flat
of constant degree `d`, for instance the morphism of spectra of a field extension of degree `d`,
separable or not. Then `f_* (f^* α) = d α` for every mixed cycle `α`. -/
theorem mixedCyclesMap_mixedCyclesPullback_of_finrank_eq (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    [IsFinite f] [Flat f] {d : ℕ} (hd : ∀ x, f.finrank x = d) (α : mixedCycles X j n m) :
    mixedCyclesMap f j n m (mixedCyclesPullback k f 0 (add_zero j) n m α) = d • α := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  apply mixedCycles_ext
  rw [coe_mixedCyclesMap, coe_mixedCyclesPullback]
  exact AlgebraicCycle.map_height_pullback_of_finrank_eq _ (fun x ↦
    (Scheme.Hom.finrank_of_isPullback _ _ _ _
      (isPullback_map_of_isPullback _ (isPullback_map f)).flip x).trans
        ((Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_map f).flip _).trans (hd _))) _

end OverField

end TauCeti.AlgebraicGeometry.Chow
