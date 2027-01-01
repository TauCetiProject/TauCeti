/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.Torus
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.ClassSet
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Translation
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Torus

/-!
# Analytic points of a Shimura datum with one point

Let `(G, X)` be a pure Shimura datum whose conjugacy class `X` is a single point. Then
`Sh_K(G, X)` is the set of double cosets `G(ℚ)\G(𝔸_f)/K`, and it is discrete when `K` is open. This
applies to the datum `(T, {h})` of a rational torus `T`, for which it reads
`Sh_K(T, {h}) = T(ℚ)\T(𝔸_f)/K`. The quotient by `T(ℚ)` remains, although `T(ℚ)` acts trivially on
the point `h`. If `G` is a torus and `K` is open, then `Sh_K(G, X)` is finite, by the finiteness of
the class number of a torus. So `Sh_K(T, {h})` is a finite discrete space.

If `G` is commutative, for example a torus, then `X` is a single point and `G(𝔸_f)` acts on
`Sh_K(G, X)` by translations. The kernel of this action is `G(ℚ) K`. For open `K` it contains the
closure of `G(ℚ)`.

If the group `G` is trivial, for example if `(G, X)` is the adjoint datum of a torus datum, then
`Sh_K(G, X)` is a single point.

## Main declarations

* `TauCeti.Shimura.AnalyticPoints.equivDoubleCosets`: the bijection
  `Sh_K(G, X) ≃ G(ℚ)\G(𝔸_f)/K` when `X` has one point.
* `TauCeti.Shimura.AnalyticPoints.discreteTopology_of_subsingleton`: the space is then discrete for
  open `K`.
* `TauCeti.Shimura.AnalyticPoints.finite_of_torus`: if `G` is a torus, the space is finite for open
  `K`.
* `TauCeti.Shimura.AnalyticPoints.translationHom`: the action of `G(𝔸_f)` on `Sh_K(G, X)` for
  commutative `G`, with kernel computed in `TauCeti.Shimura.AnalyticPoints.ker_translationHom`.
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

section Subsingleton

variable [Subsingleton D.Point] (K : Subgroup D.FiniteAdelicPoints)

/-- When `X` is a single point, `Sh_K(G, X)` is the set of double cosets `G(ℚ)\G(𝔸_f)/K`. -/
def equivDoubleCosets : AnalyticPoints D K ≃ AdelicPoints.ClassSet K :=
  .ofBijective LocallySymmetricSpace.toClassSet ⟨LocallySymmetricSpace.toClassSet_injective,
    LocallySymmetricSpace.toClassSet_surjective⟩

/-- The bijection with the double cosets sends `[x, a]_K` to the double coset of `a`. -/
@[simp]
theorem equivDoubleCosets_mk (x : D.Point) (a : D.FiniteAdelicPoints) :
    equivDoubleCosets K (LocallySymmetricSpace.mk K x a) =
      DoubleCoset.mk (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).range K a :=
  LocallySymmetricSpace.toClassSet_mk x a

/-- The double coset of `a` corresponds to `[x, a]_K`, where `x` is the point of `X`. Not `@[simp]`:
the left-hand side does not determine the term `x`. -/
theorem equivDoubleCosets_symm_mk (x : D.Point) (a : D.FiniteAdelicPoints) :
    (equivDoubleCosets K).symm
        (DoubleCoset.mk (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).range K a) =
      LocallySymmetricSpace.mk K x a :=
  (Equiv.symm_apply_eq _).2 (equivDoubleCosets_mk K x a).symm

/-- When `X` is a single point and `K` is open, `Sh_K(G, X)` is discrete. -/
theorem discreteTopology_of_subsingleton {K : Subgroup D.FiniteAdelicPoints}
    (hK : IsOpen (K : Set D.FiniteAdelicPoints)) : DiscreteTopology (AnalyticPoints D K) :=
  let _ : TopologicalSpace (AdelicPoints.ClassSet K) := ⊥
  have : DiscreteTopology (AdelicPoints.ClassSet K) := ⟨rfl⟩
  .of_continuous_injective (LocallySymmetricSpace.isLocallyConstant_toClassSet hK).continuous
    (equivDoubleCosets K).injective

end Subsingleton

-- The analytic points of a torus datum are `T(ℚ)\T(𝔸_f)/K`.
example (T : TorusCommHopfAlgCat ℚ)
    (h : CommHopfAlgCat.baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)
    (K : Subgroup (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    AnalyticPoints (PureDatum.ofTorus T h) K ≃ AdelicPoints.ClassSet K :=
  equivDoubleCosets K

/-- **The zero-dimensional Shimura varieties of a torus are finite.** If `G` is a torus and `K` is
an open subgroup of `G(𝔸_f)`, then `Sh_K(G, X)` is finite. -/
theorem finite_of_torus (hD : torusCommHopfAlgProperty ℚ D.G.obj)
    {K : Subgroup D.FiniteAdelicPoints} (hK : IsOpen (K : Set D.FiniteAdelicPoints)) :
    Finite (AnalyticPoints D K) :=
  have := hD.isCocomm
  have : Finite (AdelicPoints.ClassSet K) :=
    AdelicPoints.finite_doubleCosetQuotient_finiteDiagonal ℤ hD hK
  .of_equiv _ (equivDoubleCosets K).symm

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

/-! ### Translations for a commutative group -/

section Commutative

variable {D : PureDatum} [Coalgebra.IsCocomm ℚ D.G.obj.obj] {K : Subgroup D.FiniteAdelicPoints}

variable (K) in
/-- **Translation for a commutative group.** If `G` is commutative, then `G(𝔸_f)` acts on
`Sh_K(G, X)` for every `K`, the element `g` acting by `[x, a]_K ↦ [x, a g]_K`. -/
def translationHom : D.FiniteAdelicPoints →* Equiv.Perm (AnalyticPoints D K) where
  toFun g := (LocallySymmetricSpace.translate g fun k ↦ by rw [inv_mul_cancel_comm]).toEquiv
  map_one' := by ext s; cases s using LocallySymmetricSpace.ind; simp
  map_mul' g g' := by ext s; cases s using LocallySymmetricSpace.ind; simp [mul_assoc, mul_comm g]

/-- The translation by `g` sends `[x, a]_K` to `[x, a g]_K`. -/
@[simp]
theorem translationHom_mk (g : D.FiniteAdelicPoints) (x : D.Point) (a : D.FiniteAdelicPoints) :
    translationHom K g (LocallySymmetricSpace.mk K x a) = LocallySymmetricSpace.mk K x (a * g) := by
  simp [translationHom]

/-- The inverse of the translation by `g` sends `[x, a]_K` to `[x, a g⁻¹]_K`. -/
@[simp]
theorem translationHom_symm_mk (g : D.FiniteAdelicPoints) (x : D.Point)
    (a : D.FiniteAdelicPoints) :
    (translationHom K g).symm (LocallySymmetricSpace.mk K x a) =
      LocallySymmetricSpace.mk K x (a * g⁻¹) := by
  simp [Equiv.symm_apply_eq]

/-- For commutative `G`, the elements of `G(𝔸_f)` that act trivially on `Sh_K(G, X)` are those of
`G(ℚ) K`. -/
theorem ker_translationHom :
    (translationHom K).ker = (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).range ⊔ K := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_sup]
  constructor
  · intro hg
    have h := DFunLike.congr_fun hg (LocallySymmetricSpace.mk K (Classical.arbitrary _) 1)
    rw [translationHom_mk, one_mul, Equiv.Perm.one_apply, eq_comm,
      LocallySymmetricSpace.mk_eq_mk_iff] at h
    obtain ⟨q, k, hk, -, rfl⟩ := h
    exact ⟨_, ⟨q, rfl⟩, k, hk, by simp [AdelicPoints.rational_smul_def]⟩
  · rintro ⟨_, ⟨q, rfl⟩, k, hk, rfl⟩
    ext s
    cases s using LocallySymmetricSpace.ind with | mk x a
    rw [translationHom_mk, ← mul_assoc, LocallySymmetricSpace.mk_mul_of_mem _ _ hk, mul_comm a,
      ← AdelicPoints.rational_smul_def, Equiv.Perm.one_apply,
      ← LocallySymmetricSpace.mk_smul_smul q x a,
      Subsingleton.elim (q • x) x]

/-- If `K` is open, then an open subgroup of `G(𝔸_f)` acts trivially on `Sh_K(G, X)`. -/
theorem isOpen_ker_translationHom (hK : IsOpen (K : Set D.FiniteAdelicPoints)) :
    IsOpen ((translationHom K).ker : Set D.FiniteAdelicPoints) :=
  Subgroup.isOpen_mono (ker_translationHom (K := K) ▸ le_sup_right) hK

/-- If `K` is open, then not only `G(ℚ)` but also its closure in `G(𝔸_f)` acts trivially on
`Sh_K(G, X)`. -/
theorem rationalClosure_le_ker_translationHom (hK : IsOpen (K : Set D.FiniteAdelicPoints)) :
    D.rationalClosure ≤ (translationHom K).ker :=
  Subgroup.topologicalClosure_minimal _ (ker_translationHom (K := K) ▸ le_sup_left)
    (Subgroup.isClosed_of_isOpen _ (isOpen_ker_translationHom hK))

end Commutative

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
