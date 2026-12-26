/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SliceAbelian
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.Stable
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SupportProperty
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Class
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Subobject
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
import TauCeti.CategoryTheory.ObjectProperty.StrictSubobject

/-!
# Jordan–Hölder filtrations in the slices of a stability condition

Let `σ` be a pre-stability condition on a triangulated category `C`, with slicing `P`, central
charge `Z` and class map `v`. Each slice `P(φ)` is an abelian category (Bridgeland, Lemma 5.2;
`TauCeti.PreStabilityCondition.instAbelianFullSubcategoryP`), and its short exact sequences are
distinguished triangles of `C`. The central charges of the objects of `P(φ)` all lie on the ray
`ℝ_{≥0} · exp (iπφ)`, so `X ↦ |Z(v[X])|` is additive on the short exact sequences of `P(φ)`.

If moreover `|Z(v[A])| ≥ c > 0` for every nonzero object `A` of `P(φ)`, each step of a strictly
increasing chain `A₀ < A₁ < ⋯ < Aₙ` of subobjects of an object `X` of `P(φ)` adds at least `c` to
`|Z|`, so `n · c ≤ |Z(v[X])|`. Hence every object of `P(φ)` has finite length, at most
`|Z(v[X])| / c`, and is Artinian and Noetherian. For a stability condition with `Λ` finitely
generated such a `c` exists for all slices at once
(`TauCeti.StabilityCondition.exists_pos_le_norm_Z`), so every slice of a stability condition is an
abelian category of finite length. Bridgeland, in the paragraph after Definition 5.7, deduces the
same from local finiteness.

A composition series of an object `X` of `P(φ)` is then a *Jordan–Hölder filtration* of the
semistable object `X`: its factors are the simple objects of `P(φ)`, that is the stable objects of
phase `φ` (`TauCeti.PreStabilityCondition.isStable_obj_iff_simple`). Such a filtration exists for
every Noetherian and Artinian object of `P(φ)`, so for every object of a slice of a stability
condition, and by the Jordan–Hölder theorem for subobjects
(`CategoryTheory.Subobject.jordan_holder`, applied in the abelian category `P(φ)`) any two have the
same stable factors up to permutation and isomorphism. The class of `X` in `K₀(C)` is the sum of
the classes of the factors.

## Main results

* `TauCeti.PreStabilityCondition.norm_Z_eq_add_of_shortExact`: `|Z|` is additive on the short
  exact sequences of `P(φ)`.
* `TauCeti.PreStabilityCondition.length_mul_le_norm_Z`: a chain of subobjects of length `n` of an
  object `X` of `P(φ)` has `n · c ≤ |Z(v[X])|`.
* `TauCeti.PreStabilityCondition.length_le_floor_norm_Z_div`: the length of an object `X` of `P(φ)`
  is at most `|Z(v[X])| / c`.
* `TauCeti.PreStabilityCondition.isStable_cokernel_step`: the factors of a composition series in
  `P(φ)` are stable.
* `TauCeti.PreStabilityCondition.exists_compositionSeries_isStable`: a Noetherian and Artinian
  object of `P(φ)` has a Jordan–Hölder filtration with stable factors.
* `TauCeti.PreStabilityCondition.triangulatedK0_of_eq_sum_cokernel`: the class of an object of
  `P(φ)` is the sum of the classes of the factors of a filtration from `⊥` to `⊤`.
* `TauCeti.StabilityCondition.length_ne_top`, `TauCeti.StabilityCondition.isArtinianObject_P`,
  `TauCeti.StabilityCondition.isNoetherianObject_P`: **the slices of a stability condition have
  finite length**.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 5.2, the paragraph after it, and the paragraph after Definition 5.7.
* A. Bayer, M. Lahoz, E. Macrì, H. Nuer, A. Perry, P. Stellari, *Stability conditions in
  families*, Publ. Math. IHÉS 133 (2021), Remark 12.3: finite length of the slices from the
  support property.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `JordanHolder.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/MassHom/` (MIT licence). Its
  `IsLocallyFinite.hasJordanHolderFiltrations` also gives Jordan–Hölder filtrations of semistable
  objects with stable factors, but from local finiteness, by strict-Noetherian and strict-Artinian
  induction on the strict subobjects in a thin interval category. Here the filtrations are
  composition series in the abelian category `P(φ)`, whose finite length comes from a bound on the
  length of chains of subobjects by `|Z|`, using the support property.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated ObjectProperty

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [EssentiallySmall.{w} C]

namespace PreStabilityCondition

variable {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v)
  {φ c : ℝ}

/-- **The norm of the central charge is additive on the slice `P(φ)`.** For a short exact
sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of the abelian category `P(φ)`,
`|Z(v[X₂])| = |Z(v[X₁])| + |Z(v[X₃])|`, since all three central charges lie on the ray
`ℝ_{≥0} · exp (iπφ)`. -/
theorem norm_Z_eq_add_of_shortExact (S : ShortComplex (σ.slicing.P φ).FullSubcategory)
    (hS : S.ShortExact) :
    ‖σ.Z (v (TriangulatedK0.of S.X₂.obj))‖ =
      ‖σ.Z (v (TriangulatedK0.of S.X₁.obj))‖ + ‖σ.Z (v (TriangulatedK0.of S.X₃.obj))‖ := by
  obtain ⟨δ, hT⟩ := σ.exists_distTriang_of_shortExact S hS
  -- Rotated by `exp (-iπφ)`, the central charge of an object of `P(φ)` is its norm.
  have h (X : (σ.slicing.P φ).FullSubcategory) :
      (Complex.exp (((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I) *
        σ.Z (v (TriangulatedK0.of X.obj))).re = ‖σ.Z (v (TriangulatedK0.of X.obj))‖ := by
    simpa using σ.re_exp_mul_Z_of_mem (φ := φ) X.property
  rw [← h, ← h, ← h, TriangulatedK0.of_eq_add_of_distTriang hT, map_add, map_add, mul_add,
    Complex.add_re]

/-- **The central charge bounds the length of a chain of subobjects in a slice.** Let
`|Z(v[A])| ≥ c` for every nonzero object `A` of the slice `P(φ)`. A strictly increasing chain
`A₀ < A₁ < ⋯ < Aₙ` of subobjects, in the abelian category `P(φ)`, of an object `X` of `P(φ)`
satisfies `n · c ≤ |Z(v[X])|`. -/
theorem length_mul_le_norm_Z
    (hc : ∀ {A : C}, σ.slicing.P φ A → ¬ IsZero A → c ≤ ‖σ.Z (v (TriangulatedK0.of A))‖)
    {X : (σ.slicing.P φ).FullSubcategory} (p : LTSeries (Subobject X)) :
    p.length * c ≤ ‖σ.Z (v (TriangulatedK0.of X.obj))‖ := by
  let r (Y : (σ.slicing.P φ).FullSubcategory) : ℝ := ‖σ.Z (v (TriangulatedK0.of Y.obj))‖
  have hr : (⊤ : ObjectProperty (σ.slicing.P φ).FullSubcategory).IsAdditiveOn r :=
    (isAdditiveOn_iff _ _).2 fun S hS _ _ _ ↦ σ.norm_Z_eq_add_of_shortExact S hS
  -- Every subobject is strict for the property satisfied by every object.
  let q : LTSeries ((⊤ : ObjectProperty (σ.slicing.P φ).FullSubcategory).strictSubobjects X) :=
    p.map (fun A ↦ ⟨A, (⊤ : ObjectProperty _).mem_strictSubobjects_iff.2 ⟨trivial, trivial⟩⟩)
      fun _ _ h ↦ h
  rw [← nsmul_eq_mul]
  exact hr.length_nsmul_le (fun _ _ ↦ norm_nonneg _)
    (fun Y _ hY ↦ hc Y.property fun h ↦ hY ((σ.slicing.P φ).ι.isZero_of_isZero_obj h)) trivial
    (fun _ _ _ _ _ ↦ trivial) q

/-- **Objects of a slice have finite length.** If `|Z(v[A])| ≥ c > 0` for every nonzero object `A`
of the slice `P(φ)`, then every object `X` of the abelian category `P(φ)` has length at most
`|Z(v[X])| / c`. -/
theorem length_le_floor_norm_Z_div (hc₀ : 0 < c)
    (hc : ∀ {A : C}, σ.slicing.P φ A → ¬ IsZero A → c ≤ ‖σ.Z (v (TriangulatedK0.of A))‖)
    (X : (σ.slicing.P φ).FullSubcategory) :
    length X ≤ ⌊‖σ.Z (v (TriangulatedK0.of X.obj))‖ / c⌋₊ := by
  rw [← WithBot.coe_le_coe, coe_length]
  refine iSup_le fun p ↦ ?_
  exact_mod_cast Nat.le_floor ((le_div_iff₀ hc₀).2 (σ.length_mul_le_norm_Z hc p))

/-- **The factors of a Jordan–Hölder filtration are stable.** The factors of a composition series
of subobjects of an object of the abelian category `P(φ)` are stable objects of `C`. -/
theorem isStable_cokernel_step {X : (σ.slicing.P φ).FullSubcategory}
    (s : CompositionSeries (Subobject X)) (i : Fin s.length) :
    σ.IsStable (cokernel (Subobject.ofLE (s i.castSucc) (s i.succ) (s.step i).le)).obj :=
  σ.isStable_obj_iff_simple.2 inferInstance

/-- **Jordan–Hölder filtrations exist.** A Noetherian and Artinian object `X` of the abelian
category `P(φ)` has a composition series of subobjects from `⊥` to `⊤`, all of whose factors are
stable objects of `C`. Any two such series have the same factors up to permutation and isomorphism
(`CategoryTheory.Subobject.jordan_holder`). -/
theorem exists_compositionSeries_isStable (X : (σ.slicing.P φ).FullSubcategory)
    [IsNoetherianObject X] [IsArtinianObject X] :
    ∃ s : CompositionSeries (Subobject X), s.head = ⊥ ∧ s.last = ⊤ ∧
      ∀ i, σ.IsStable (cokernel (Subobject.ofLE (s i.castSucc) (s i.succ) (s.step i).le)).obj :=
  have ⟨s, hb, ht⟩ := exists_compositionSeries_of_isNoetherianObject_isArtinianObject X
  ⟨s, hb, ht, σ.isStable_cokernel_step s⟩

/-- **The class of an object of a slice is the sum of the classes of its factors.** For a chain
`⊥ = s 0 ≤ s 1 ≤ ⋯ ≤ s n = ⊤` of subobjects of an object `X` of the abelian category `P(φ)`, the
class of `X` in `K₀(C)` is the sum of the classes of the quotients `s (i + 1) / s i`. For a
Jordan–Hölder filtration these are the classes of the stable factors of `X`. -/
theorem triangulatedK0_of_eq_sum_cokernel {X : (σ.slicing.P φ).FullSubcategory} {n : ℕ}
    (s : Fin (n + 1) → Subobject X) (hs : Monotone s) (h₀ : s 0 = ⊥)
    (h₁ : s (Fin.last n) = ⊤) :
    TriangulatedK0.of X.obj = ∑ i : Fin n, TriangulatedK0.of
      (cokernel (Subobject.ofLE (s i.castSucc) (s i.succ) (hs i.castSucc_le_succ))).obj := by
  -- `X ↦ [X]` is additive on the short exact sequences of `P(φ)`, which are distinguished
  -- triangles of `C`, so it sums over the finite flag of the chain `s`.
  simpa only [ExactStructure.FiniteFlag.piece_ofSubobjects] using
    (ExactStructure.FiniteFlag.ofSubobjects (Q := ⊤)
      (P := (⊤ : ObjectProperty (σ.slicing.P φ).FullSubcategory)) ⟨fun _ _ _ ↦ trivial⟩
      (X := ⟨X, trivial⟩) s hs (fun _ ↦ trivial) h₀ h₁ fun _ ↦ trivial).obj_eq_sum_piece
      ⟨fun Y ↦ TriangulatedK0.of Y.obj.obj, fun S hS ↦
        have ⟨_, hT⟩ := σ.exists_distTriang_of_shortExact _ <|
          (ExactStructure.abelian_conflation _).1 <|
            (ExactStructure.fullSubcategory_conflation_iff _ _).1 hS
        TriangulatedK0.of_eq_add_of_distTriang hT⟩

end PreStabilityCondition

namespace StabilityCondition

variable {Λ : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ] {v : TriangulatedK0.{w} C →+ Λ}
  (σ : StabilityCondition v)

/-- **The slices of a stability condition have finite length**, for `Λ` finitely generated: every
object of the abelian category `P(φ)` has finite length. -/
theorem length_ne_top {φ : ℝ} (X : (σ.slicing.P φ).FullSubcategory) : length X ≠ ⊤ :=
  have ⟨_, hc₀, hc⟩ := σ.exists_pos_le_norm_Z
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (σ.length_le_floor_norm_Z_div hc₀ hc X)

/-- Every object of a slice of a stability condition is Artinian, for `Λ` finitely generated. -/
instance isArtinianObject_P {φ : ℝ} (X : (σ.slicing.P φ).FullSubcategory) : IsArtinianObject X :=
  isArtinianObject_of_length_ne_top (σ.length_ne_top X)

/-- Every object of a slice of a stability condition is Noetherian, for `Λ` finitely generated. -/
instance isNoetherianObject_P {φ : ℝ} (X : (σ.slicing.P φ).FullSubcategory) :
    IsNoetherianObject X :=
  isNoetherianObject_of_length_ne_top (σ.length_ne_top X)

end StabilityCondition

end TauCeti
