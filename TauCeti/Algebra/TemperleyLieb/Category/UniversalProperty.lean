/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorPow.SelfDual.Basic
public import TauCeti.Combinatorics.PlanarMatching.Generator
public import TauCeti.Combinatorics.PlanarMatching.Presentation
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.Algebra.TemperleyLieb.Category.Presentation
import TauCeti.CategoryTheory.Functor.MapBijective
import TauCeti.CategoryTheory.Monoidal.Free.CupCapWord
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import TauCeti.Combinatorics.PlanarMatching.Tower

/-!
# The universal property of the Temperley–Lieb diagram category

The Temperley–Lieb diagram category `TauCeti.TLDiagCat` is presented, as a monoidal category, by
one self-dual object whose closed circle is central. In other words, the comparison functor
`TauCeti.CircleCentralSelfDualityCat.toTLDiagCat` from the monoidal category
`TauCeti.CircleCentralSelfDualityCat` with this presentation is an equivalence. Consequently every
self-duality `ExactPairing V V` in a monoidal category `C`, whose closed circle can be moved past
`V`, determines a strong monoidal functor `TauCeti.TLDiagCat.lift V hc : TLDiagCat ⥤ C` sending
a single boundary point to `V`, the cup to the coevaluation and the cap to the evaluation. It is
unique up to a monoidal natural isomorphism compatible with the identifications of the images of
the boundary point. The category `C` need not be braided, linear or strict.

The hypothesis on the closed circle is necessary
(`TauCeti.TLDiagCat.circlesCommuteAt_of_sendsSelfDuality`), because a diagram records only the
number of its closed circles.

## Main definitions

* `TauCeti.CircleCentralSelfDualityCat.equivTLDiagCat`: the comparison functor as an equivalence.
* `TauCeti.TLDiagCat.lift`: the strong monoidal functor determined by a self-duality with central
  closed circle.
* `TauCeti.TLDiagCat.liftObjIso`: the image of a single boundary point under `lift V hc` is `V`.

## Main results

* `TauCeti.CircleCentralSelfDualityCat.toTLDiagCat_map_tlGen`: the comparison functor sends the
  Temperley–Lieb generators on the tensor powers to the diagram generators.
* The comparison functor `toTLDiagCat` is faithful, full and an equivalence, as instances.
* `TauCeti.TLDiagCat.lift_sendsSelfDuality`: `lift V hc` sends the self-duality of a single
  boundary point to that of `V`.
* `TauCeti.TLDiagCat.lift_unique`: every strong monoidal functor with this property is monoidally
  isomorphic to `lift V hc`.

## Implementation notes

Bending a self-dual factor from the source of a morphism to its target is a bijection preserved by
the comparison functor. So it suffices to prove faithfulness on morphisms from the unit, and
fullness on endomorphisms.

Morphisms from the unit are words in cups and caps, and equalities between them reduce to
equalities between words in the Temperley–Lieb generators and the closed circle
(`TauCeti.IsCupCapWord.eq_of_forall_isTLWord`). Such words are compared in the presented
Temperley–Lieb algebra over `ℤ[X]` with loop value `X`, which acts on the monoid algebra of the
endomorphisms and which is isomorphic to the diagram algebra
(`TauCeti.TemperleyLieb.toTLAlg_bijective`). Fullness on endomorphisms follows the tower
decomposition of diagrams, as in the proof that the generators generate the diagram algebras.

## References

* V. F. R. Jones, *Index for subfactors*, Invent. Math. 72 (1983), 1–25.
* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace TauCeti

/-! ### Words in the generators and the presented algebra -/

section Presented

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : C) [ExactPairing V V]

open Polynomial in
/-- The presented Temperley–Lieb algebra with generic loop value `X` acts on the monoid algebra of
the endomorphisms of `tensorPow V n`, when the closed circle can be moved past `V`: the generators
act as the endomorphisms `tlGen V n i` and the loop value as the closed circle. -/
private theorem exists_ringHom_monoidAlgebra (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V) (n : ℕ) :
    ∃ ψ : TemperleyLieb ℤ[X] X n →+* MonoidAlgebra ℤ (End (tensorPow V n)),
      (∀ i : Fin (n - 1), ψ (TemperleyLieb.e X i) =
        MonoidAlgebra.of ℤ _ (End.of (tlGen V n i))) ∧
      ∀ t, ψ ((X : ℤ[X]) • t) =
        MonoidAlgebra.of ℤ _ (End.of (tensorPowCup V n ≫ tensorPowCap V n)) * ψ t := by
  set c := MonoidAlgebra.of ℤ (End (tensorPow V n))
    (End.of (tensorPowCup V n ≫ tensorPowCap V n))
  have hcomm (x : MonoidAlgebra ℤ (End (tensorPow V n))) : Commute c x :=
    MonoidAlgebra.of_commute
      (fun f ↦ End.ext (tensorPowCup_comp_tensorPowCap_comp f.asHom).symm) x
  have haeval (p : ℤ[X]) (x : MonoidAlgebra ℤ (End (tensorPow V n))) :
      aeval c p * x = x * aeval c p :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton ℤ c)
      (hcomm x).symm).symm.eq
  let : Algebra ℤ[X] (MonoidAlgebra ℤ (End (tensorPow V n))) :=
    (aeval c).toRingHom.toAlgebra' haeval
  have hX (x : MonoidAlgebra ℤ (End (tensorPow V n))) : (X : ℤ[X]) • x = c * x := by
    rw [Algebra.smul_def]
    exact congrArg (· * x) (aeval_X c)
  let ψ := tensorPowTLLift (R := ℤ[X]) (δ := X) V hc n (MonoidAlgebra.of ℤ _) (aeval_X c).symm
  exact ⟨ψ.toRingHom, fun i ↦ tensorPowTLLift_e _ _ _ _ i,
    fun t ↦ (map_smul ψ _ t).trans (hX _)⟩

end Presented

namespace CircleCentralSelfDualityCat

/-! ### Endomorphisms of tensor powers of the generator as diagrams -/

/-- The comparison functor sends the `n`-th tensor power of the generator to `n` boundary
points. -/
@[simp]
theorem toTLDiagCat_obj_tensorPow (n : ℕ) :
    toTLDiagCat.obj (tensorPow generator n) = TLDiagCat.of n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (toTLDiagCat_obj_tensor _ _).trans ?_
    rw [ih, toTLDiagCat_obj_generator]
    exact TLDiagCat.ext (Nat.add_comm 1 n)

/-- The image of an endomorphism of a tensor power of the generator, as a diagram on `n` points. -/
private def toDiagram {n : ℕ} (f : tensorPow generator n ⟶ tensorPow generator n) :
    TLDiagCat.of n ⟶ TLDiagCat.of n :=
  eqToHom (toTLDiagCat_obj_tensorPow n).symm ≫ toTLDiagCat.map f ≫
    eqToHom (toTLDiagCat_obj_tensorPow n)

private theorem toDiagram_id (n : ℕ) : toDiagram (𝟙 (tensorPow generator n)) = 𝟙 _ := by
  simp [toDiagram]

private theorem toDiagram_comp {n : ℕ} (f g : tensorPow generator n ⟶ tensorPow generator n) :
    toDiagram (f ≫ g) = toDiagram f ≫ toDiagram g := by
  simp [toDiagram]

private theorem diagram_toDiagram {n : ℕ} (f : tensorPow generator n ⟶ tensorPow generator n) :
    (toDiagram f).diagram = TLDiagram.cast (congrArg TLDiagCat.as (toTLDiagCat_obj_tensorPow n))
      (congrArg TLDiagCat.as (toTLDiagCat_obj_tensorPow n)) (toTLDiagCat.map f).diagram := by
  simp [toDiagram]

private theorem diagram_toDiagram_whiskerLeft {n : ℕ}
    (f : tensorPow generator n ⟶ tensorPow generator n) :
    (toDiagram (n := n + 1) (generator ◁ f)).diagram =
      TLDiagram.cast (Nat.add_comm 1 n) (Nat.add_comm 1 n)
        ((TLDiagram.id 1).tensor (toDiagram f).diagram) := by
  rw [diagram_toDiagram, diagram_toDiagram, lift_map_whiskerLeft,
    TLDiagCat.diagram_whiskerLeft, TLDiagram.tensor_cast, TLDiagram.cast_cast]
  -- The two casts are along equalities of the same numbers of points.
  rfl

/-- The comparison functor sends the cap followed by the cup of the generator to the diagram
`cap ≫ cup`. -/
private theorem toTLDiagCat_map_cap_cup :
    toTLDiagCat.map (ε_ generator generator ≫ η_ generator generator) =
      TLDiagCat.cap ≫ TLDiagCat.cup := by
  rw [Functor.map_comp, lift_map_coevaluation, lift_map_evaluation, TLDiagCat.coevaluation_one,
    TLDiagCat.evaluation_one]
  -- The two sides differ only in implicit objects: `toTLDiagCat` sends the generator to `of 1`
  -- by definition.
  rfl

private theorem toDiagram_tlGen_zero (n : ℕ) :
    toDiagram (tlGen generator (n + 2) 0) = TLDiagCat.e (n + 2) (0 : Fin (n + 1)) := by
  have h : tlGen generator (n + 2) 0 = (α_ generator generator (tensorPow generator n)).inv ≫
      (ε_ generator generator ≫ η_ generator generator) ▷ tensorPow generator n ≫
        (α_ generator generator (tensorPow generator n)).hom := by
    simp [tlGen_zero, tensorPowCap_def, tensorPowCup_def]
  rw [toDiagram, h, Functor.map_comp, Functor.map_comp, lift_map_whiskerRight,
    lift_map_associator_hom, lift_map_associator_inv, toTLDiagCat_map_cap_cup]
  have key {Y : TLDiagCat} (hY : Y = TLDiagCat.of n)
      (hY' : TLDiagCat.of (n + 2) = TLDiagCat.of 1 ⊗ TLDiagCat.of 1 ⊗ Y) :
      eqToHom hY' ≫ ((α_ (TLDiagCat.of 1) (TLDiagCat.of 1) Y).inv ≫
          (TLDiagCat.cap ≫ TLDiagCat.cup) ▷ Y ≫ (α_ (TLDiagCat.of 1) (TLDiagCat.of 1) Y).hom) ≫
            eqToHom hY'.symm = TLDiagCat.e (n + 2) (0 : Fin (n + 1)) := by
    subst hY
    rw [TLDiagCat.e_zero, TLDiagCat.associator_inv, TLDiagCat.associator_hom]
    simp
  exact key (toTLDiagCat_obj_tensorPow n) _

private theorem toDiagram_tlGen {n i : ℕ} (h : i < n - 1) :
    toDiagram (tlGen generator n i) = TLDiagCat.e n ⟨i, h⟩ := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact toDiagram_tlGen_zero n
    | succ i =>
      ext1
      rw [tlGen_succ_succ, diagram_toDiagram_whiskerLeft, ih (by omega)]
      exact TLDiagCat.cast_id_tensor_diagram_e n ⟨i, by omega⟩

/-- **The comparison functor on the Temperley–Lieb generators**: the cap followed by the cup at the
factors `i` and `i + 1` of the generator is sent to the diagram generator `TLDiagCat.e n i`. -/
theorem toTLDiagCat_map_tlGen {n i : ℕ} (h : i < n - 1) :
    toTLDiagCat.map (tlGen generator n i) =
      eqToHom (toTLDiagCat_obj_tensorPow n) ≫ TLDiagCat.e n ⟨i, h⟩ ≫
        eqToHom (toTLDiagCat_obj_tensorPow n).symm := by
  rw [← toDiagram_tlGen h, toDiagram]
  simp

private theorem linearize_toDiagram_circle {R : Type*} [CommRing R] (δ : R) (n : ℕ) :
    (TLCat.linearize R δ).map (toDiagram (tensorPowCup generator n ≫ tensorPowCap generator n)) =
      δ • 𝟙 (TLCat.of n) := by
  have h : toTLDiagCat.map (tensorPowCup generator n ≫ tensorPowCap generator n) =
      (λ_ _).inv ≫ TLDiagCat.circle ▷ toTLDiagCat.obj (tensorPow generator n) ≫ (λ_ _).hom := by
    rw [tensorPowCup_comp_tensorPowCap, Functor.map_comp, Functor.map_comp, lift_map_whiskerRight,
      lift_map_leftUnitor_hom, lift_map_leftUnitor_inv, toTLDiagCat_map_circle]
    -- The two sides differ only in that `toTLDiagCat` is, by definition, the `lift` at `of 1`.
    rfl
  rw [toDiagram, h]
  simp only [Functor.map_comp, eqToHom_map, TLCat.linearize_map_whiskerRight,
    TLCat.linearize_map_leftUnitor_hom, TLCat.linearize_map_leftUnitor_inv,
    TLCat.linearize_map_circle]
  -- The circle is now the scalar `δ` on the unit, which acts on every object by `δ`.
  have key (Y : TLCat R δ) :
      (λ_ Y).inv ≫ (δ • 𝟙 (𝟙_ (TLCat R δ))) ▷ Y ≫ (λ_ Y).hom = δ • 𝟙 Y := by
    simp
  refine (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _) (key _)).trans ?_
  have cancel {X Y : TLCat R δ} (h : X = Y) :
      eqToHom h.symm ≫ (δ • 𝟙 X) ≫ eqToHom h = δ • 𝟙 Y := by
    subst h
    simp
  -- `linearize` sends `n` boundary points to `TLCat.of n` by definition.
  exact cancel (congrArg (TLCat.linearize R δ).obj (toTLDiagCat_obj_tensorPow n))

open Polynomial in
/-- A word in the generators is determined by its diagram. -/
private theorem eq_of_isTLWord {n : ℕ} {f g : tensorPow generator n ⟶ tensorPow generator n}
    (hf : IsTLWord generator f) (hg : IsTLWord generator g)
    (h : toTLDiagCat.map f = toTLDiagCat.map g) : f = g := by
  obtain ⟨ψ, hψe, hψX⟩ := exists_ringHom_monoidAlgebra generator circlesCommuteAt_generator n
  -- Each word is the image of an element of the presented algebra which also computes its diagram.
  have key {f : tensorPow generator n ⟶ tensorPow generator n} (hf : IsTLWord generator f) :
      ∃ t, ψ t = MonoidAlgebra.of ℤ _ (End.of f) ∧ TemperleyLieb.toTLAlg ℤ[X] X n t =
        End.of ((TLCat.linearize ℤ[X] X).map (toDiagram f)) := by
    induction hf with
    | id =>
      refine ⟨1, by rw [map_one, End.of_id, map_one], ?_⟩
      rw [toDiagram_id, map_one]
      exact End.ext ((TLCat.linearize ℤ[X] X).map_id (TLDiagCat.of n)).symm
    | @comp_tlGen f _ i ih =>
      obtain ⟨t, ht, ht'⟩ := ih
      by_cases hi : i < n - 1
      · refine ⟨TemperleyLieb.e X ⟨i, hi⟩ * t, ?_, ?_⟩
        · rw [map_mul, hψe, ht, ← map_mul, ← End.of_comp]
        · rw [map_mul, ht', TemperleyLieb.toTLAlg_e, toDiagram_comp, toDiagram_tlGen hi,
            Functor.map_comp, End.of_comp, ← TLAlg.asHom_e]
          -- `End.of x.asHom` is `x` by structure eta.
          rfl
      · exact ⟨t, by rw [tlGen_eq_id _ (by omega), Category.comp_id, ht],
          by rw [tlGen_eq_id _ (by omega), Category.comp_id, ht']⟩
    | @comp_circle f _ ih =>
      obtain ⟨t, ht, ht'⟩ := ih
      refine ⟨(X : ℤ[X]) • t, ?_, ?_⟩
      · rw [hψX, ht, ← map_mul, ← End.of_comp]
      · rw [map_smul, ht', toDiagram_comp, Functor.map_comp, linearize_toDiagram_circle,
          Linear.comp_smul, End.of_smul]
        exact congrArg (X • End.of ·) (Category.comp_id _).symm
  obtain ⟨s, hs, hs'⟩ := key hf
  obtain ⟨t, ht, ht'⟩ := key hg
  have hst : s = t := (TemperleyLieb.toTLAlg_bijective ℤ[X] X n).1 (by
    rw [hs', ht', toDiagram, h, toDiagram])
  rw [← hst, hs] at ht
  exact congrArg End.asHom (MonoidAlgebra.of_injective ht)

/-! ### The comparison functor is an equivalence -/

/-- The comparison functor commutes with bending the first factor of the source of a morphism to
the target, by the self-duality of the generator and that of a single boundary point. -/
private theorem toTLDiagCat_map_tensorLeftHomEquiv {X Z : CircleCentralSelfDualityCat}
    (f : generator ⊗ X ⟶ Z) :
    toTLDiagCat.map (tensorLeftHomEquiv X generator generator Z f) =
      tensorLeftHomEquiv (toTLDiagCat.obj X) (TLDiagCat.of 1) (TLDiagCat.of 1)
        (toTLDiagCat.obj Z) (toTLDiagCat.map f) := by
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, Functor.map_comp, lift_map_whiskerLeft,
    lift_map_whiskerRight, lift_map_associator_hom, lift_map_leftUnitor_inv,
    lift_map_coevaluation]
  -- The generator is sent to `of 1` and tensor products to tensor products by definition.
  rfl

private theorem map_injective_tensorUnit (Y : CircleCentralSelfDualityCat) :
    Function.Injective (toTLDiagCat.map : (𝟙_ _ ⟶ Y) → _) := by
  intro f g h
  obtain ⟨len, e, h₀, he⟩ := exists_iso_forall_isCupCapWord
  have hf := he f
  have hg := he g
  -- Read both words as starting from the zeroth tensor power.
  generalize e (𝟙_ _) = e₀ at hf hg
  generalize len (𝟙_ CircleCentralSelfDualityCat) = m at h₀ e₀ hf hg
  subst h₀
  have key := hf.eq_of_forall_isTLWord circlesCommuteAt_generator hg fun p hp hq ↦
    eq_of_isTLWord hp hq (by simp only [Functor.map_comp, h])
  simpa using key

private theorem map_injective_tensorPow (n : ℕ) (Y : CircleCentralSelfDualityCat) :
    Function.Injective (toTLDiagCat.map : (tensorPow generator n ⟶ Y) → _) := by
  induction n generalizing Y with
  | zero => exact map_injective_tensorUnit Y
  | succ n ih =>
    exact fun f g h ↦ (tensorLeftHomEquiv _ generator generator Y).injective <| ih _ <| by
      rw [toTLDiagCat_map_tensorLeftHomEquiv, toTLDiagCat_map_tensorLeftHomEquiv, h]

/-- **The comparison functor is faithful**: morphisms of the presented monoidal category with the
same diagram are equal. -/
instance : toTLDiagCat.Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨n, ⟨e⟩⟩ := exists_nonempty_iso_tensorPow X
    rw [← cancel_epi e.inv]
    exact map_injective_tensorPow n Y (by simp only [Functor.map_comp, h])

/-- The tensor powers of the generator with parentheses to the left. -/
private abbrev leftPow : ℕ → CircleCentralSelfDualityCat
  | 0 => 𝟙_ _
  | n + 1 => leftPow n ⊗ generator

private def leftPowIso : (n : ℕ) → (leftPow n ≅ tensorPow generator n)
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (leftPowIso n) generator ≪≫ tensorPowSuccIso generator n

private theorem toTLDiagCat_obj_leftPow (n : ℕ) :
    toTLDiagCat.obj (leftPow n) = TLDiagCat.of n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (toTLDiagCat_obj_tensor _ _).trans (congrArg (· ⊗ TLDiagCat.of 1) ih)

/-- The diagrams on `n` points in the image of the comparison functor. -/
private def IsImage {n : ℕ} (f : TLDiagCat.of n ⟶ TLDiagCat.of n) : Prop :=
  ∃ h : leftPow n ⟶ leftPow n, toTLDiagCat.map h =
    eqToHom (toTLDiagCat_obj_leftPow n) ≫ f ≫ eqToHom (toTLDiagCat_obj_leftPow n).symm

private theorem IsImage.comp {n : ℕ} {f g : TLDiagCat.of n ⟶ TLDiagCat.of n} (hf : IsImage f)
    (hg : IsImage g) : IsImage (f ≫ g) := by
  obtain ⟨h, hh⟩ := hf
  obtain ⟨k, hk⟩ := hg
  exact ⟨h ≫ k, by simp [hh, hk]⟩

private theorem IsImage.whiskerRight {n : ℕ} {f : TLDiagCat.of n ⟶ TLDiagCat.of n}
    (hf : IsImage f) : IsImage (n := n + 1) (f ▷ TLDiagCat.of 1) := by
  obtain ⟨h, hh⟩ := hf
  refine ⟨h ▷ generator, ?_⟩
  rw [lift_map_whiskerRight, hh]
  have key {Y : TLDiagCat} (hY : Y = TLDiagCat.of n)
      (hY' : Y ⊗ TLDiagCat.of 1 = TLDiagCat.of (n + 1)) :
      (eqToHom hY ≫ f ≫ eqToHom hY.symm) ▷ TLDiagCat.of 1 =
        eqToHom hY' ≫ f ▷ TLDiagCat.of 1 ≫ eqToHom hY'.symm := by
    subst hY
    simp
  exact key _ _

private theorem isImage_e_last (n : ℕ) : IsImage (TLDiagCat.e (n + 2) (Fin.last n)) := by
  refine ⟨(α_ (leftPow n) generator generator).hom ≫
    leftPow n ◁ (ε_ generator generator ≫ η_ generator generator) ≫
      (α_ (leftPow n) generator generator).inv, ?_⟩
  rw [TLDiagCat.e_last, Functor.map_comp, Functor.map_comp, lift_map_whiskerLeft,
    lift_map_associator_hom, lift_map_associator_inv, toTLDiagCat_map_cap_cup]
  have key {Y : TLDiagCat} (hY : Y = TLDiagCat.of n)
      (hY' : (Y ⊗ TLDiagCat.of 1) ⊗ TLDiagCat.of 1 = TLDiagCat.of (n + 2)) :
      (α_ Y (TLDiagCat.of 1) (TLDiagCat.of 1)).hom ≫ Y ◁ (TLDiagCat.cap ≫ TLDiagCat.cup) ≫
          (α_ Y (TLDiagCat.of 1) (TLDiagCat.of 1)).inv =
        eqToHom hY' ≫ TLDiagCat.of n ◁ (TLDiagCat.cap ≫ TLDiagCat.cup) ≫ eqToHom hY'.symm := by
    subst hY
    rw [TLDiagCat.associator_hom, TLDiagCat.associator_inv]
  exact key (toTLDiagCat_obj_leftPow n) _

private theorem isImage (n : ℕ) (f : TLDiagCat.of n ⟶ TLDiagCat.of n) : IsImage f := by
  have h₀ (f : TLDiagCat.of 0 ⟶ TLDiagCat.of 0) : IsImage f := by
    obtain ⟨h, hh⟩ := toTLDiagCat_map_surjective_tensorUnit f
    -- `leftPow 0` is the unit, which `toTLDiagCat` sends to `of 0` by definition, so both
    -- `eqToHom`s are identities. `rw` and `simp` do not see this, so the unit laws are applied as
    -- terms.
    exact ⟨h, hh.trans ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n, f, ih with
  | 0, f, _ => exact h₀ f
  | 1, f, _ =>
    -- The only matching on one strand is the identity, so `f` is a number of circles next to it.
    have hf : f = (TLDiagCat.Hom.mk ⟨PlanarMatching.nested 0, f.diagram.circles⟩ :
        TLDiagCat.of 0 ⟶ TLDiagCat.of 0) ▷ TLDiagCat.of 1 := by
      ext1
      refine TLDiagram.ext ((PlanarMatching.subsingleton_of_le_two (by decide)).elim _ _) ?_
      simp
    rw [hf]
    exact (h₀ _).whiskerRight
  | n + 2, f, ih =>
    rcases
      TLDiagCat.exists_eq_whiskerRight_or_exists_eq_whiskerRight_comp_e_comp_whiskerRight f with
      ⟨g, rfl⟩ | ⟨g, h, rfl⟩
    · exact (ih (n + 1) (by omega) g).whiskerRight
    · exact (ih (n + 1) (by omega) g).whiskerRight.comp
        ((isImage_e_last n).comp (ih (n + 1) (by omega) h).whiskerRight)

private theorem map_surjective_tensorPow_self (n : ℕ) : Function.Surjective
    (toTLDiagCat.map : (tensorPow generator n ⟶ tensorPow generator n) → _) := by
  refine ((toTLDiagCat.map_bijective_iff_of_iso (leftPowIso n) (leftPowIso n)).2
    ⟨toTLDiagCat.map_injective, fun f ↦ ?_⟩).2
  obtain ⟨h, hh⟩ := isImage n (eqToHom (toTLDiagCat_obj_leftPow n).symm ≫ f ≫
    eqToHom (toTLDiagCat_obj_leftPow n))
  exact ⟨h, by simpa using hh⟩

private theorem map_surjective_tensorPow_add_iff (a m n : ℕ) :
    Function.Surjective
        (toTLDiagCat.map : (tensorPow generator (m + a) ⟶ tensorPow generator n) → _) ↔
      Function.Surjective
        (toTLDiagCat.map : (tensorPow generator m ⟶ tensorPow generator (n + a)) → _) := by
  induction a generalizing n with
  | zero => rfl
  | succ a ih =>
    -- Bend the first factor of the source to the target.
    have h := funext fun f ↦ toTLDiagCat_map_tensorLeftHomEquiv
      (X := tensorPow generator (m + a)) (Z := tensorPow generator n) f
    have h' := ((tensorLeftHomEquiv _ generator generator _).surjective_comp _).symm.trans
      ((congrArg Function.Surjective h).to_iff.trans (Equiv.comp_surjective _ _))
    refine h'.symm.trans ((ih (n + 1)).trans ?_)
    rw [Nat.add_right_comm n 1 a, Nat.add_assoc n a 1]

private theorem map_surjective_tensorPow (m n : ℕ) : Function.Surjective
    (toTLDiagCat.map : (tensorPow generator m ⟶ tensorPow generator n) → _) := by
  intro f
  -- A diagram has an even number of boundary points, so it bends to an endomorphism.
  have hmn : Even (m + n) := by
    simpa [toTLDiagCat_obj_tensorPow] using TLDiagCat.nonempty_hom_iff.mp ⟨f⟩
  obtain ⟨k, hk⟩ := hmn
  suffices Function.Surjective
      (toTLDiagCat.map : (tensorPow generator m ⟶ tensorPow generator n) → _) from this f
  rcases le_total m k with h | h
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain rfl : n = m + a + a := by omega
    exact (map_surjective_tensorPow_add_iff a m (m + a)).1 (map_surjective_tensorPow_self _)
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain rfl : k = n + a := by omega
    exact (map_surjective_tensorPow_add_iff a (n + a) n).2 (map_surjective_tensorPow_self _)

/-- **The comparison functor is full**: every diagram is composed of cups and caps. -/
instance : toTLDiagCat.Full where
  map_surjective {X Y} := by
    obtain ⟨m, ⟨e⟩⟩ := exists_nonempty_iso_tensorPow X
    obtain ⟨n, ⟨e'⟩⟩ := exists_nonempty_iso_tensorPow Y
    exact ((toTLDiagCat.map_bijective_iff_of_iso e e').1
      ⟨toTLDiagCat.map_injective, map_surjective_tensorPow m n⟩).2

/-- **The presentation of the Temperley–Lieb diagram category**: the comparison functor from the
monoidal category presented by a self-dual object with central closed circle is an equivalence. -/
instance : toTLDiagCat.IsEquivalence where

/-- **The presentation of the Temperley–Lieb diagram category**, as an equivalence of categories:
the comparison functor `toTLDiagCat` with its inverse. -/
noncomputable def equivTLDiagCat : CircleCentralSelfDualityCat ≌ TLDiagCat :=
  toTLDiagCat.asEquivalence

/-- The forward functor of `equivTLDiagCat` is the comparison functor. -/
@[simp]
theorem equivTLDiagCat_functor : equivTLDiagCat.functor = toTLDiagCat := (rfl)

noncomputable instance : equivTLDiagCat.functor.Monoidal :=
  inferInstanceAs toTLDiagCat.Monoidal

noncomputable instance : equivTLDiagCat.inverse.Monoidal :=
  equivTLDiagCat.inverseMonoidal

instance : equivTLDiagCat.IsMonoidal :=
  inferInstanceAs (letI := equivTLDiagCat.inverseMonoidal; equivTLDiagCat.IsMonoidal)

private theorem equivTLDiagCat_functor_sendsSelfDuality :
    SendsSelfDuality equivTLDiagCat.functor (TLDiagCat.of 1)
      (liftObjIso (TLDiagCat.of 1) (TLDiagCat.circlesCommuteAt _ _)) :=
  lift_sendsSelfDuality _ _

end CircleCentralSelfDualityCat

namespace TLDiagCat

open CircleCentralSelfDualityCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : C) [ExactPairing V V]
  (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V)

/-- **The universal property of the Temperley–Lieb diagram category**: a self-duality of an object
`V` of a monoidal category whose closed circle is central at `V` determines a functor out of
`TLDiagCat`, sending a single boundary point to `V`, the cup to the coevaluation and the cap to the
evaluation. -/
noncomputable def lift : TLDiagCat ⥤ C :=
  equivTLDiagCat.inverse ⋙ CircleCentralSelfDualityCat.lift V hc

noncomputable instance : (lift V hc).Monoidal :=
  inferInstanceAs (equivTLDiagCat.inverse ⋙ CircleCentralSelfDualityCat.lift V hc).Monoidal

/-- A functor out of `TLDiagCat` sends the identification of the image of the generator, under the
interpretation at a single boundary point, to the identity. -/
private theorem map_liftObjIso_hom {D : Type*} [Category* D] (F : TLDiagCat ⥤ D) :
    F.map (CircleCentralSelfDualityCat.liftObjIso (of 1) (circlesCommuteAt _ _)).hom =
      𝟙 (F.obj (of 1)) :=
  (congrArg F.map (liftObjIso_hom _ _)).trans (F.map_id _)

private noncomputable def inverseObjIso : equivTLDiagCat.inverse.obj (of 1) ≅ generator :=
  equivTLDiagCat.inverse.mapIso (CircleCentralSelfDualityCat.liftObjIso (of 1)
    (circlesCommuteAt _ _)).symm ≪≫ (equivTLDiagCat.unitIso.app generator).symm

private theorem inverseObjIso_inv :
    inverseObjIso.inv = equivTLDiagCat.unitIso.hom.app generator := by
  -- The two isomorphisms composed in `inverseObjIso` meet at objects which are equal only by
  -- definition, so `simp` and `rw` cannot compute the inverse of the composite. It is, by
  -- definition, the unit followed by the functor applied to the identification of the generator.
  refine (congrArg (equivTLDiagCat.unitIso.hom.app generator ≫ ·)
    (map_liftObjIso_hom equivTLDiagCat.inverse)).trans ?_
  exact Category.comp_id _

/-- The image of a single boundary point under `lift V hc` is `V`. -/
noncomputable def liftObjIso : (lift V hc).obj (of 1) ≅ V :=
  (CircleCentralSelfDualityCat.lift V hc).mapIso inverseObjIso ≪≫
    CircleCentralSelfDualityCat.liftObjIso V hc

/-- The functor `lift V hc` sends the self-duality of a single boundary point, by the cup and the
cap, to the self-duality of `V`. -/
theorem lift_sendsSelfDuality : SendsSelfDuality (lift V hc) V (liftObjIso V hc) :=
  equivTLDiagCat_functor_sendsSelfDuality.inverse.comp
    (CircleCentralSelfDualityCat.lift_sendsSelfDuality V hc)

/-- **Uniqueness of the interpretation**: a strong monoidal functor out of `TLDiagCat` sending the
self-duality of a single boundary point to that of `V` is monoidally naturally isomorphic to
`lift V hc`, compatibly with the identifications of the images of the boundary point with `V`. -/
theorem lift_unique (G : TLDiagCat ⥤ C) [G.Monoidal] (e : G.obj (of 1) ≅ V)
    (he : SendsSelfDuality G V e) :
    ∃ i : G ≅ lift V hc, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (of 1) = e.hom ≫ (liftObjIso V hc).inv := by
  obtain ⟨i, hi, hi'⟩ := CircleCentralSelfDualityCat.lift_unique V hc
    (equivTLDiagCat.functor ⋙ G) _ (equivTLDiagCat_functor_sendsSelfDuality.comp he)
  refine ⟨i.isoInverseComp, NatTrans.IsMonoidal.isMonoidal_isoInverseComp_hom i, ?_⟩
  have hn := i.hom.naturality (equivTLDiagCat.unitIso.hom.app generator)
  have hu := equivTLDiagCat.counitInv_app_functor generator
  have h : i.isoInverseComp.hom.app (equivTLDiagCat.functor.obj generator) =
      i.hom.app generator ≫ (CircleCentralSelfDualityCat.lift V hc).map
        (equivTLDiagCat.unitIso.hom.app generator) := by
    rw [Iso.isoInverseComp_hom_app, hu]
    exact hn
  -- `equivTLDiagCat.functor` sends the generator to `of 1` by definition, and the identification
  -- given by `SendsSelfDuality.comp` is by definition `G.map` of that of the generator, which is
  -- the identity, followed by `e`.
  have hgen : i.hom.app generator = e.hom ≫ (CircleCentralSelfDualityCat.liftObjIso V hc).inv :=
    hi'.trans <| congrArg (· ≫ (CircleCentralSelfDualityCat.liftObjIso V hc).inv) <|
      (congrArg (· ≫ e.hom) (map_liftObjIso_hom G)).trans (Category.id_comp _)
  -- `lift V hc` is by definition a composite functor, and `liftObjIso V hc` the corresponding
  -- composite isomorphism.
  have hV : (liftObjIso V hc).inv = (CircleCentralSelfDualityCat.liftObjIso V hc).inv ≫
      (CircleCentralSelfDualityCat.lift V hc).map (equivTLDiagCat.unitIso.hom.app generator) :=
    congrArg (_ ≫ (CircleCentralSelfDualityCat.lift V hc).map ·) inverseObjIso_inv
  refine h.trans ?_
  rw [hgen, hV]
  exact Category.assoc _ _ _

end TLDiagCat

end TauCeti
