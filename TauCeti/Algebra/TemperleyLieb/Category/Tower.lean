/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Algebra.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.Combinatorics.PlanarMatching.Tower

/-!
# The tower of Temperley–Lieb diagram algebras

The inclusion `TauCeti.TLAlg.incl R δ n` adds one straight strand on the right of a diagram
on `n` strands. It is an algebra homomorphism because right tensoring is an additive linear
functor. On the diagram basis it inserts the matching of a single straight strand between the
bottom and top boundaries, without creating a circle or changing a coefficient.

`TauCeti.TLAlg.incl_injective` proves injectivity over every commutative ring, at every loop
value, including zero: right tensoring in the linear diagram category is faithful. These
inclusions are the tower maps used to formulate the Markov property of a diagrammatic trace.
The comparison map `TauCeti.TemperleyLieb.toTLAlg` from the presented algebras intertwines them
with the strand inclusions `TauCeti.TemperleyLieb.strandIncl`
(`TauCeti.TemperleyLieb.toTLAlg_strandIncl`). On `n + 2` strands the last generator, the one the
Markov property involves, is the cap followed by the cup on the last two strands
(`TauCeti.TLAlg.asHom_e_last`).

More generally `TauCeti.TLAlg.inclMid R δ a k b` adds `a` straight strands on the left and `b` on
the right of a diagram on `k` strands, `x ↦ 𝟙_a ⊗ x ⊗ 𝟙_b`. It shifts the index of each generator
by `a` (`TauCeti.TLAlg.inclMid_e`). As equations of morphisms, straight strands on the right keep
the index of a generator and straight strands on the left shift it
(`TauCeti.TLAlg.asHom_e_whiskerRight`, `TauCeti.TLAlg.whiskerLeft_asHom_e`).

A diagram with more top points than bottom points ends with a cup on two adjacent points. This gives
an induction principle for the morphisms `of n ⟶ of m` with `n < m`
(`TauCeti.TLCat.hom_cup_induction`).
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLAlg

universe u

variable (R : Type u) [CommRing R] (δ : R) (n : ℕ)

/-- The tower inclusion of diagram algebras, adding a straight strand on the right. -/
noncomputable def incl : TLAlg R δ n →ₐ[R] TLAlg R δ (n + 1) :=
  (tensorRight (TLCat.of 1 : TLCat R δ)).mapEndAlgHom R (TLCat.of n)

/-- The tower inclusion acts on underlying morphisms by right whiskering with one strand. -/
@[simp]
theorem asHom_incl (x : TLAlg R δ n) :
    (incl R δ n x).asHom = x.asHom ▷ (TLCat.of 1 : TLCat R δ) := by
  simpa only [incl, Functor.flip_obj_map, curriedTensor_map_app] using
    (tensorRight (TLCat.of 1 : TLCat R δ)).mapEndAlgHom_asHom R (TLCat.of n) x

/-- A basis diagram is sent to the basis diagram obtained by adding a rightmost straight
strand. In particular no power of the loop parameter is introduced. -/
@[simp]
theorem incl_diagBasis (x : PlanarMatching (n + n)) :
    incl R δ n (End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) x)) =
      End.of (TLCat.diagBasis (TLCat.of (n + 1)) (TLCat.of (n + 1))
        (TLDiagram.tensor ⟨x, 0⟩ (TLDiagram.id 1)).matching) := by
  apply End.ext
  rw [asHom_incl]
  -- Reduce the asHom projections of the two End.of constructors.
  dsimp only
  -- Tensoring objects adds their strand counts: of n ⊗ of 1 is of (n + 1).
  exact TLCat.diagBasis_whiskerRight x (TLCat.of 1 : TLCat R δ)

/-- Adding a straight strand on the right preserves each existing generator. -/
@[simp]
theorem incl_e (i : Fin (n - 1)) :
    incl R δ n (e R δ i) = e R δ (Fin.castLE (by omega) i) := by
  apply End.ext
  rw [asHom_incl, asHom_e_eq_diagBasis, asHom_e_eq_diagBasis,
    TLCat.diagBasis_whiskerRight]
  -- Tensoring objects adds their strand counts, so both basis vectors have the same endpoints.
  congr 1
  have he : (⟨(TLDiagCat.e n i).diagram.matching, 0⟩ : TLDiagram n n) =
      (TLDiagCat.e n i).diagram :=
    TLDiagram.ext rfl (TLDiagCat.circles_e n i).symm
  rw [he]
  exact congrArg TLDiagram.matching (TLDiagCat.diagram_e_tensor_id n i)

/-- The inclusion of diagram algebras adding `a` straight strands on the left and `b` on the right,
`x ↦ 𝟙_a ⊗ x ⊗ 𝟙_b`. -/
noncomputable def inclMid (a k b : ℕ) : TLAlg R δ k →ₐ[R] TLAlg R δ (a + k + b) :=
  ((tensorRight (TLCat.of b : TLCat R δ)).mapEndAlgHom R (TLCat.of (a + k))).comp
    ((tensorLeft (TLCat.of a : TLCat R δ)).mapEndAlgHom R (TLCat.of k))

/-- The inclusion `inclMid` acts on underlying morphisms by whiskering on both sides. -/
@[simp]
theorem asHom_inclMid (a k b : ℕ) (x : TLAlg R δ k) :
    (inclMid R δ a k b x).asHom =
      ((TLCat.of a : TLCat R δ) ◁ x.asHom) ▷ (TLCat.of b : TLCat R δ) :=
  ((tensorRight (TLCat.of b : TLCat R δ)).mapEndAlgHom_asHom R (TLCat.of (a + k)) _).trans
    (congrArg (tensorRight (TLCat.of b : TLCat R δ)).map
      ((tensorLeft (TLCat.of a : TLCat R δ)).mapEndAlgHom_asHom R (TLCat.of k) x))

/-- Adding `a` straight strands on the left and `b` on the right shifts the index of a generator
by `a`. -/
@[simp]
theorem inclMid_e (a k b : ℕ) (i : Fin (k - 1)) :
    inclMid R δ a k b (e R δ i) = e R δ ⟨a + i, by omega⟩ := by
  apply End.ext
  rw [asHom_inclMid, asHom_e, asHom_e, ← TLDiagCat.whiskerLeft_e_whiskerRight]
  exact ((TLCat.linearize_map_whiskerRight _ _).trans
    (congrArg (· ▷ _) (TLCat.linearize_map_whiskerLeft _ _))).symm

/-- A generator with `b` straight strands added on the right is the generator with the same
index. -/
theorem asHom_e_whiskerRight (b : ℕ) (i : Fin (n - 1)) :
    ((e R δ i).asHom ▷ TLCat.of b : (TLCat.of (n + b) : TLCat R δ) ⟶ TLCat.of (n + b)) =
      (e R δ (⟨i, by omega⟩ : Fin (n + b - 1))).asHom := by
  -- `of n ⊗ of b` is `of (n + b)` by definition (`TLCat.tensorObj_of`); both steps use this.
  induction b with
  | zero => exact TLCat.whiskerRight_of_zero _
  | succ b ih =>
    have h := congrArg End.asHom (incl_e (R := R) (δ := δ) (n := n + b) ⟨i, by omega⟩)
    rw [asHom_incl, ← ih] at h
    exact (TLCat.whiskerRight_of_whiskerRight_of_one _ b).symm.trans h

/-- A generator with `a` straight strands added on the left is the generator with index shifted by
`a`. -/
theorem whiskerLeft_asHom_e (a : ℕ) {k : ℕ} (i : Fin (k - 1)) :
    (TLCat.of a ◁ (e R δ i).asHom : (TLCat.of (a + k) : TLCat R δ) ⟶ TLCat.of (a + k)) =
      (e R δ (⟨a + i, by omega⟩ : Fin (a + k - 1))).asHom := by
  have h := congrArg End.asHom (inclMid_e (R := R) (δ := δ) a k 0 i)
  rw [asHom_inclMid] at h
  -- `of a ⊗ of k` is `of (a + k)` by definition (`TLCat.tensorObj_of`).
  exact (TLCat.whiskerRight_of_zero _).symm.trans h

/-- A generator is compatible with transport along an equality of the numbers of strands. -/
@[reassoc]
theorem asHom_e_comp_eqToHom {m : ℕ} (h : n = m) (i : Fin (n - 1)) :
    (e R δ i).asHom ≫ eqToHom (congrArg TLCat.of h) =
      eqToHom (congrArg TLCat.of h) ≫ (e R δ (⟨i, by omega⟩ : Fin (m - 1))).asHom := by
  subst h
  simp

/-- The last generator on `n + 2` strands is the cap followed by the cup on the last two strands,
to the right of `n` straight strands. -/
theorem asHom_e_last :
    (e R δ (Fin.last n) : TLAlg R δ (n + 2)).asHom = TLCat.of n ◁ (TLCat.cap ≫ TLCat.cup) := by
  rw [asHom_e, TLDiagCat.e_last, TLCat.linearize_map_whiskerLeft, Functor.map_comp,
    TLCat.linearize_map_cap, TLCat.linearize_map_cup]
  -- `(TLCat.linearize R δ).obj (TLDiagCat.of n)` is `TLCat.of n` by definition
  -- (`TLCat.linearize_obj_of`); it types the morphisms, so it cannot be rewritten.
  rfl

/-- Adding a strand preserves all coefficients, pushing them forward along the injection
of planar matchings. -/
theorem coeff_incl (x : TLAlg R δ n) :
    (incl R δ n x).asHom.coeff = Finsupp.mapDomain
      (fun y => (TLDiagram.tensor ⟨y, 0⟩ (TLDiagram.id 1)).matching) x.asHom.coeff := by
  rw [asHom_incl, TLCat.coeff_whiskerRight]

/-- The diagram-algebra tower inclusions are injective at every loop value over every
commutative ring, with no nontriviality or invertibility assumption. -/
theorem incl_injective : Function.Injective (incl R δ n) :=
  ((tensorRight (TLCat.of 1 : TLCat R δ)).mapEndAlgHom_injective_iff R (TLCat.of n)).2
    (tensorRight (TLCat.of 1 : TLCat R δ)).map_injective

end TauCeti.TLAlg

namespace TauCeti.TemperleyLieb

universe u

variable {R : Type u} [CommRing R] {δ : R}

/-- **Tower compatibility**: the comparison map intertwines adding a strand on the right in the
presented algebra (`TauCeti.TemperleyLieb.strandIncl`) and in the diagram algebra
(`TauCeti.TLAlg.incl`). -/
@[simp]
theorem toTLAlg_strandIncl {n : ℕ} (x : TemperleyLieb R δ (n + 1)) :
    toTLAlg R δ (n + 2) (strandIncl x) = TLAlg.incl R δ (n + 1) (toTLAlg R δ (n + 1) x) := by
  have h : (toTLAlg R δ (n + 2)).comp strandIncl =
      (TLAlg.incl R δ (n + 1)).comp (toTLAlg R δ (n + 1)) := hom_ext fun i => by
    simp only [AlgHom.comp_apply, strandIncl_e, toTLAlg_e, TLAlg.incl_e]
    exact congrArg (TLAlg.e R δ) (Fin.ext (by simp))
  exact DFunLike.congr_fun h x

end TauCeti.TemperleyLieb

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R} {n m : ℕ}

/-- **Induction on morphisms to more points than they start from**: to prove a property of all
morphisms `of n ⟶ of m` with `n < m`, it is enough to prove that it is closed under linear
combinations, and that it holds for a morphism to two points fewer followed by a cup on two adjacent
points, with straight strands on both sides. -/
@[elab_as_elim]
theorem hom_cup_induction (hnm : n < m) {motive : ((of n : TLCat R δ) ⟶ of m) → Prop}
    (zero : motive 0) (add : ∀ f g, motive f → motive g → motive (f + g))
    (smul : ∀ (r : R) f, motive f → motive (r • f))
    (cup : ∀ (a b : ℕ) (h : a + 2 + b = m) (g : (of n : TLCat R δ) ⟶ of (a + b)),
      motive (g ≫ ((of a ◁ cup : (of a : TLCat R δ) ⟶ of (a + 2)) ▷ of b :
        (of (a + b) : TLCat R δ) ⟶ of (a + 2 + b)) ≫ eqToHom (congrArg of h)))
    (f : (of n : TLCat R δ) ⟶ of m) : motive f := by
  induction f using hom_induction with
  | zero => exact zero
  | add f g hf hg => exact add f g hf hg
  | smul r f hf => exact smul r f hf
  | basis x =>
    obtain ⟨a, b, rfl, g, hg⟩ :=
      TLDiagram.exists_eq_comp_tensor_cup_of_through_ne (⟨x, 0⟩ : TLDiagram n m)
        ((TLDiagram.through_le_bottom _).trans_lt hnm).ne
    rw [TLDiagram.cast_refl, Equiv.refl_apply] at hg
    have h := cup a b rfl ((linearize R δ).map (TLDiagCat.Hom.mk g : TLDiagCat.of n ⟶ .of (a + b)))
    rw [eqToHom_refl, Category.comp_id, ← linearize_map_cup] at h
    have hc : diagBasis (of n) (of (a + 2 + b)) x = (linearize R δ).map
        ((TLDiagCat.Hom.mk g : TLDiagCat.of n ⟶ .of (a + b)) ≫
          (TLDiagCat.of a ◁ TLDiagCat.cup) ▷ TLDiagCat.of b) := by
      rw [diagBasis_eq_linearize_map]
      refine congrArg _ (TLDiagCat.hom_ext (hg.trans ?_))
      rw [TLDiagCat.diagram_comp, TLDiagCat.diagram_whiskerRight, TLDiagCat.diagram_whiskerLeft,
        TLDiagCat.diagram_cup]
    rw [hc, Functor.map_comp, linearize_map_whiskerRight, linearize_map_whiskerLeft]
    -- Linearization does not change the numbers of points, by definition (`linearize_obj_of`).
    exact h

end TauCeti.TLCat
