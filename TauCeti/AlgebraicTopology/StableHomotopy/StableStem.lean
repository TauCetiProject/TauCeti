/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.AlgebraicTopology.Sphere.Suspension

/-!
# The stable stems

Let `Sⁿ` be the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`, pointed at its north pole, and
let `E : πₘ₊₁(Sⁿ) →* πₘ₊₂(Sⁿ⁺¹)` be the suspension homomorphism of spheres
(`TauCeti.sphereSuspensionHom`), which sends the class `ιₙ` of the collapse `Iⁿ → Sⁿ` to `ιₙ₊₁`
(`TauCeti.sphereSuspensionHom_sphereGenLoopClass`).

For `k ≥ 0` the groups `πₖ₊ⱼ₊₂(Sʲ⁺²)`, `j ≥ 0`, are abelian, and the suspension homomorphisms
form a sequence

`πₖ₊₂(S²) → πₖ₊₃(S³) → πₖ₊₄(S⁴) → ⋯`

of abelian groups (`TauCeti.stableStemSequence`). Its colimit in `AddCommGrpCat` is the `k`-th
**stable stem** `πₖˢ` (`TauCeti.stableStem`). By the Freudenthal suspension theorem the sequence
is eventually constant, from `πₖ₊ₙ(Sⁿ)` with `n ≥ k + 2` on, but the colimit is defined without
it. Its structure maps `ιⱼ : πₖ₊ⱼ₊₂(Sʲ⁺²) → πₖˢ` (`TauCeti.stableStem.ι`) are compatible with
suspension (`TauCeti.stableStem.sphereSuspensionHom_comp_ι`), every element of `πₖˢ` comes from
some sphere (`TauCeti.stableStem.exists_ι_eq`), a class becomes zero in `πₖˢ` exactly when some
iterated suspension of it is zero (`TauCeti.stableStem.ι_eq_zero_iff`), and a compatible family
of homomorphisms out of the unstable groups descends uniquely (`TauCeti.stableStem.desc`,
`TauCeti.stableStem.hom_ext`). The sequence starts at `S²` so that every term is abelian; omitting
finitely many terms does not change the colimit.

## Main declarations

* `TauCeti.stableStemSequence`: the sequence `j ↦ πₖ₊ⱼ₊₂(Sʲ⁺²)` of suspension homomorphisms.
* `TauCeti.stableStem`: the stable stem `πₖˢ`, its colimit in `AddCommGrpCat`.
* `TauCeti.stableStem.ι`, `TauCeti.stableStem.desc`: its structure maps and universal property,
  also stated as the colimit cocone `TauCeti.stableStem.isColimitCocone`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.2 (the
  Freudenthal suspension theorem and the stable homotopy groups `πᵢˢ`).
* H. Toda, *Composition Methods in Homotopy Groups of Spheres*, Annals of Mathematics Studies 49,
  Princeton University Press, 1962, Chapter I.
-/

public section

noncomputable section

open CategoryTheory Limits Metric
open scoped unitInterval Topology Topology.Homotopy

namespace TauCeti

/-! ### The stable stems -/

variable (k : ℕ)

/-- The sequence of suspension homomorphisms `πₖ₊₂(S²) → πₖ₊₃(S³) → πₖ₊₄(S⁴) → ⋯`, with
`πₖ₊ⱼ₊₂(Sʲ⁺²)` in degree `j`, as abelian groups. Its colimit is the stable stem
`TauCeti.stableStem k`. Its objects are exposed, so that the structure maps of the stable stem
apply to classes in the homotopy groups of spheres. -/
@[expose] def stableStemSequence : ℕ ⥤ AddCommGrpCat.{0} :=
  Functor.ofSequence
    (X := fun j ↦ AddCommGrpCat.of (Additive
      (π_ (k + j + 2) (sphere (0 : EuclideanSpace ℝ (Fin (j + 2 + 1))) 1)
        (sphereNorthPole (j + 2)))))
    fun j ↦ AddCommGrpCat.ofHom (sphereSuspensionHom (j + 2) (k + j + 1)).toAdditive

/-- The term of degree `j` of the stable-stem sequence is `πₖ₊ⱼ₊₂(Sʲ⁺²)`, written additively.
This is not a `simp` lemma: it would rewrite the types of elements and morphisms. -/
theorem stableStemSequence_obj (j : ℕ) :
    (stableStemSequence k).obj j = AddCommGrpCat.of (Additive
      (π_ (k + j + 2) (sphere (0 : EuclideanSpace ℝ (Fin (j + 2 + 1))) 1)
        (sphereNorthPole (j + 2)))) :=
  rfl

/-- The step `j → j + 1` of the stable-stem sequence is the suspension homomorphism. -/
@[simp]
theorem stableStemSequence_map_succ (j : ℕ) :
    (stableStemSequence k).map (homOfLE (j.le_add_right 1)) =
      AddCommGrpCat.ofHom (sphereSuspensionHom (j + 2) (k + j + 1)).toAdditive :=
  Functor.ofSequence_map_homOfLE_succ _ j

/-- The `k`-th **stable stem** `πₖˢ`, the colimit in `AddCommGrpCat` of the homotopy groups
`πₖ₊ⱼ₊₂(Sʲ⁺²)` under the suspension homomorphisms (`TauCeti.stableStemSequence`). -/
def stableStem : AddCommGrpCat.{0} :=
  colimit (stableStemSequence k)

namespace stableStem

/-- The structure map `πₖ₊ⱼ₊₂(Sʲ⁺²) → πₖˢ` of the stable stem. -/
def ι (j : ℕ) : (stableStemSequence k).obj j ⟶ stableStem k :=
  colimit.ι (stableStemSequence k) j

/-- The structure maps of the stable stem are compatible with all the maps of the stable-stem
sequence, the iterated suspensions. -/
@[reassoc (attr := simp)]
theorem map_comp_ι {i j : ℕ} (f : i ⟶ j) : (stableStemSequence k).map f ≫ ι k j = ι k i :=
  colimit.w (stableStemSequence k) f

/-- The structure maps of the stable stem are compatible with suspension: `ιⱼ₊₁ ∘ E = ιⱼ`. -/
@[simp, reassoc]
theorem sphereSuspensionHom_comp_ι (j : ℕ) :
    AddCommGrpCat.ofHom (sphereSuspensionHom (j + 2) (k + j + 1)).toAdditive ≫ ι k (j + 1) =
      ι k j := by
  rw [← stableStemSequence_map_succ]
  exact map_comp_ι k _

/-- The structure maps of the stable stem are compatible with suspension, elementwise: a class
and its suspension have the same image in `πₖˢ`. -/
@[simp]
theorem ι_sphereSuspensionHom (j : ℕ)
    (a : π_ (k + j + 2) (sphere (0 : EuclideanSpace ℝ (Fin (j + 2 + 1))) 1)
      (sphereNorthPole (j + 2))) :
    ι k (j + 1) (Additive.ofMul (sphereSuspensionHom (j + 2) (k + j + 1) a)) =
      ι k j (Additive.ofMul a) :=
  ConcreteCategory.congr_hom (sphereSuspensionHom_comp_ι k j) (Additive.ofMul a)

/-- Every element of the stable stem comes from the homotopy group of some sphere. -/
theorem exists_ι_eq (x : stableStem k) :
    ∃ (j : ℕ) (a : (stableStemSequence k).obj j), ι k j a = x :=
  Concrete.colimit_exists_rep (stableStemSequence k) x

/-- A class becomes zero in the stable stem exactly when one of its iterated suspensions is
zero. -/
theorem ι_eq_zero_iff {j : ℕ} (a : (stableStemSequence k).obj j) :
    ι k j a = 0 ↔ ∃ (l : ℕ) (h : j ≤ l), (stableStemSequence k).map (homOfLE h) a = 0 := by
  -- `ι` is the colimit inclusion, and `0` is the image of `0`
  have h := Concrete.colimit_rep_eq_iff_exists (stableStemSequence k) (i := j) (j := j) a 0
  rw [map_zero] at h
  refine h.trans ⟨fun ⟨l, f, g, h⟩ ↦ ⟨l, leOfHom f, ?_⟩,
    fun ⟨l, hl, h⟩ ↦ ⟨l, homOfLE hl, homOfLE hl, ?_⟩⟩
  · rwa [Subsingleton.elim g f, map_zero] at h
  · rw [h, map_zero]

/-- Morphisms out of the stable stem are determined by their composites with the structure
maps. -/
@[ext]
theorem hom_ext {A : AddCommGrpCat.{0}} {f g : stableStem k ⟶ A}
    (h : ∀ j, ι k j ≫ f = ι k j ≫ g) : f = g :=
  colimit.hom_ext h

/-- **The universal property of the stable stem**: homomorphisms `fⱼ : πₖ₊ⱼ₊₂(Sʲ⁺²) → A`
compatible with suspension, `fⱼ₊₁ ∘ E = fⱼ`, descend to a homomorphism `πₖˢ → A`. -/
def desc {A : AddCommGrpCat.{0}} (f : ∀ j, (stableStemSequence k).obj j ⟶ A)
    (hf : ∀ j, (stableStemSequence k).map (homOfLE (j.le_add_right 1)) ≫ f (j + 1) = f j) :
    stableStem k ⟶ A :=
  colimit.desc (stableStemSequence k)
    { pt := A
      ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj A) f fun j ↦ by
        rw [hf, Functor.const_obj_map]
        exact (Category.comp_id _).symm }

/-- The descended homomorphism restricts to `fⱼ` on `πₖ₊ⱼ₊₂(Sʲ⁺²)`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem ι_desc {A : AddCommGrpCat.{0}} (f : ∀ j, (stableStemSequence k).obj j ⟶ A)
    (hf : ∀ j, (stableStemSequence k).map (homOfLE (j.le_add_right 1)) ≫ f (j + 1) = f j)
    (j : ℕ) :
    ι k j ≫ desc k f hf = f j :=
  colimit.ι_desc _ j

/-- The structure maps `ιⱼ : πₖ₊ⱼ₊₂(Sʲ⁺²) → πₖˢ` as a cocone under the stable-stem sequence. -/
@[expose, simps] def cocone : Cocone (stableStemSequence k) where
  pt := stableStem k
  ι :=
    { app := ι k
      naturality := fun _ _ f ↦ (map_comp_ι k f).trans (Category.comp_id _).symm }

/-- The stable stem is the colimit of the stable-stem sequence, with structure maps `ιⱼ`. -/
def isColimitCocone : IsColimit (cocone k) :=
  (colimit.isColimit (stableStemSequence k)).ofIsoColimit
    (Cocone.ext (Iso.refl (stableStem k)) fun _ ↦ Category.comp_id _)

/-! ### The unit of the zeroth stable stem -/

/-- The class `ιₙ` of the collapse `Iⁿ → Sⁿ`, read in `π_q(Sⁿ)` for a degree `q` equal to `n`
but not definitionally so, such as the degree `0 + j + 2` of the zeroth stable-stem sequence. -/
private def sphereGenLoopClassOfEq {q n : ℕ} (h : q = n) :
    π_ q (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) := by
  subst h
  exact sphereGenLoopClass q

private theorem sphereSuspensionHom_sphereGenLoopClassOfEq {q n : ℕ} [NeZero n] (h : q + 1 = n) :
    sphereSuspensionHom n q (sphereGenLoopClassOfEq h) =
      sphereGenLoopClassOfEq (show q + 2 = n + 1 by omega) := by
  subst h
  exact sphereSuspensionHom_sphereGenLoopClass q

private theorem orderOf_sphereGenLoopClassOfEq {q n : ℕ} (h : q + 1 = n) :
    orderOf (sphereGenLoopClassOfEq h) = 0 := by
  subst h
  exact orderOf_sphereGenLoopClass q

/-- The class `ιⱼ₊₂` in degree `j` of the zeroth stable-stem sequence. -/
private def sphereGenLoopClassSeq (j : ℕ) : (stableStemSequence 0).obj j :=
  Additive.ofMul (sphereGenLoopClassOfEq (show 0 + j + 2 = j + 2 by omega))

/-- The iterated suspensions of `ι₂` in the zeroth stable-stem sequence are the classes `ιⱼ₊₂`. -/
private theorem stableStemSequence_map_sphereGenLoopClassSeq (j : ℕ) :
    (stableStemSequence 0).map (homOfLE (Nat.zero_le j)) (sphereGenLoopClassSeq 0) =
      sphereGenLoopClassSeq j := by
  induction j with
  | zero => exact ConcreteCategory.congr_hom ((stableStemSequence 0).map_id 0) _
  | succ j ih =>
    rw [← homOfLE_comp (Nat.zero_le j) (j.le_add_right 1), Functor.map_comp,
      ConcreteCategory.comp_apply, ih, stableStemSequence_map_succ]
    exact congrArg Additive.ofMul (sphereSuspensionHom_sphereGenLoopClassOfEq _)

/-- **The unit of the zeroth stable stem has infinite order.** The image in `π₀ˢ` of the class
`ι₂ ∈ π₂(S²)` of the collapse `I² → S²`, which suspends to `ιₙ` in every `πₙ(Sⁿ)`, has infinite
additive order; in particular `π₀ˢ` is nontrivial. -/
theorem addOrderOf_ι_sphereGenLoopClass :
    addOrderOf (ι 0 0 (Additive.ofMul (sphereGenLoopClass 2))) = 0 := by
  -- `ι₂` is read in the degree `0 + 0 + 2` of the zeroth stable-stem sequence; the degrees `2` and
  -- `0 + 0 + 2` agree only definitionally, so the goal is restated with `change`.
  change addOrderOf (ι 0 0 (sphereGenLoopClassSeq 0)) = 0
  refine addOrderOf_eq_zero_iff'.2 fun m hm h ↦ ?_
  rw [← map_nsmul, ι_eq_zero_iff] at h
  obtain ⟨j, hj, h⟩ := h
  -- The `j`-th iterated suspension of `m • ι₂` is `m • ιⱼ₊₂`, which is not zero.
  rw [map_nsmul, stableStemSequence_map_sphereGenLoopClassSeq] at h
  -- in multiplicative notation `h` says that `ιⱼ₊₂ ^ m = 1`
  exact orderOf_eq_zero_iff'.1 (orderOf_sphereGenLoopClassOfEq _) m hm
    (congrArg Additive.toMul h)

end stableStem

end TauCeti
