/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.RingTheory.Etale.Coordinates

/-!
# The universal point of étale coordinates on Hodge pairs

Let `R` be a `k`-algebra with coordinates `x : ι → R` that are étale, in the sense that
`MvPolynomial.aeval x : k[X_i] → R` is formally étale. Maps out of `R` then lift uniquely along the
square-zero extension `R ⊕ R^ι → R` once the images of the `x i` are prescribed
(`RingHom.FormallyEtale.existsUnique_algHom_trivSqZeroExt_aeval`). The lift of the identity with
`x i ↦ (x i, e i)` is the *universal point* `u : R → R ⊕ R^ι`, and the Hodge pair `(R, R^ι)`
together with `u` represents the functor `(A, M) ↦ Hom_k(R, A ⊕ M)` on Hodge pairs: every
`k`-algebra map `R → sqZeroExt.obj P` is `u` followed by `sqZeroExt.map f` for exactly one
morphism `f : (R, R^ι) ⟶ P`.

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair.univPoint`: the universal point `u : R → R ⊕ R^ι`, with
  `fst_univPoint`, `univPoint_coord` and `snd_univPoint_coord`; it is the only such lift of the
  identity (`eq_univPoint`).
* `TauCeti.CommAlgCat.HodgePair.univPoint_comp_sqZeroExt_map_apply`: the point
  `u ≫ sqZeroExt.map f` attached to a morphism `f : (R, R^ι) ⟶ P`, with
  `fst_univPoint_comp_sqZeroExt_map` and `snd_univPoint_comp_sqZeroExt_map_coord`.
* `TauCeti.CommAlgCat.HodgePair.univPoint_comp_sqZeroExt_map_bijective` and
  `TauCeti.CommAlgCat.HodgePair.univPointCorepresentableBy`: `(R, R^ι)` with `u` corepresents
  `P ↦ Hom_k(R, sqZeroExt.obj P)` on Hodge pairs.

## Provenance

Adapted from `New.Variety.EtaleChart.existsUnique_univPoint`, `New.Variety.EtaleChart.univPoint`,
`New.Variety.EtaleChart.univPoint_coordinate` and
`New.Variety.EtaleChart.bijective_pointMap_univPoint` in `grh/src/Lib/Cohomology/Hodge/Site.lean`
of grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from étale charts over a field to formally étale coordinates over a
commutative ring.
-/

public section

open CategoryTheory MvPolynomial TrivSqZeroExt

namespace TauCeti.CommAlgCat.HodgePair

universe u

variable {k : Type u} [CommRing k] {R : _root_.CommAlgCat.{u} k} {ι : Type u} [Fintype ι]
  [LinearOrder ι] {x : ι → R} (hx : (aeval (R := k) x).toRingHom.FormallyEtale)

/-- The **universal point** `u : R → R ⊕ R^ι` of formally étale coordinates `x : ι → R`: the lift
of the identity of `R` with `u (x i) = (x i, e i)`. -/
noncomputable def univPoint : R ⟶ sqZeroExt.obj ((withIndex ι).obj R) :=
  _root_.CommAlgCat.ofHom (hx.existsUnique_algHom_trivSqZeroExt_aeval (AlgHom.id k R)
    (fun i ↦ (Pi.single i 1 : ι → R))).exists.choose

/-- The universal point lifts the identity: its first component is the identity of `R`. -/
@[simp]
theorem fst_univPoint (r : R) : ((univPoint hx).hom r).fst = r :=
  DFunLike.congr_fun (hx.existsUnique_algHom_trivSqZeroExt_aeval (AlgHom.id k R)
    (fun i ↦ (Pi.single i 1 : ι → R))).exists.choose_spec.1 r

/-- The universal point sends the coordinate `x i` to `(x i, e i)`. -/
theorem univPoint_coord (i : ι) :
    (univPoint hx).hom (x i) = (inl (x i) + inr (Pi.single i 1) : TrivSqZeroExt R (ι → R)) :=
  (hx.existsUnique_algHom_trivSqZeroExt_aeval (AlgHom.id k R)
    (fun i ↦ (Pi.single i 1 : ι → R))).exists.choose_spec.2 i

/-- The second component of the universal point at the coordinate `x i` is the basis vector
`e i`. -/
@[simp]
theorem snd_univPoint_coord (i : ι) : ((univPoint hx).hom (x i)).snd = Pi.single i 1 := by
  -- Read off from the defining lift, whose type is a plain `TrivSqZeroExt`.
  have h := congrArg TrivSqZeroExt.snd ((hx.existsUnique_algHom_trivSqZeroExt_aeval
    (AlgHom.id k R) (fun i ↦ (Pi.single i 1 : ι → R))).exists.choose_spec.2 i)
  simp only [snd_add, snd_inl, snd_inr, zero_add] at h
  exact h

/-- **Uniqueness of the universal point.** A lift of the identity of `R` to `R ⊕ R^ι` sending
each `x i` to `(x i, e i)` is the universal point. -/
theorem eq_univPoint {u : R ⟶ sqZeroExt.obj ((withIndex ι).obj R)}
    (h₁ : ∀ r, (u.hom r).fst = r) (h₂ : ∀ i, u.hom (x i) = inl (x i) + inr (Pi.single i 1)) :
    u = univPoint hx :=
  _root_.CommAlgCat.hom_ext <|
    (hx.existsUnique_algHom_trivSqZeroExt_aeval (AlgHom.id k R)
      (fun i ↦ (Pi.single i 1 : ι → R))).unique ⟨AlgHom.ext h₁, h₂⟩
      ⟨AlgHom.ext (fst_univPoint hx), univPoint_coord hx⟩

/-- Composing the universal point with `sqZeroExt.map f` gives `r ↦ (f.alg r, f.mod (u r).2)`. -/
theorem univPoint_comp_sqZeroExt_map_apply {P : HodgePair k} (f : (withIndex ι).obj R ⟶ P)
    (r : R) : (univPoint hx ≫ sqZeroExt.map f).hom r =
      (inl (f.alg r) + inr (f.mod ((univPoint hx).hom r).snd) :
        TrivSqZeroExt P.baseAlg (P.Index → P.baseAlg)) := by
  rw [_root_.CommAlgCat.hom_comp, AlgHom.comp_apply]
  -- `sqZeroExt_map_hom_apply` is stated in `TrivSqZeroExt X.baseAlg _` rather than in the carrier
  -- of `sqZeroExt.obj X`, which `rw` does not see through.
  erw [sqZeroExt_map_hom_apply]
  rw [fst_univPoint]
  rfl

/-- The first component of `u ≫ sqZeroExt.map f` is `f.alg`. -/
theorem fst_univPoint_comp_sqZeroExt_map {P : HodgePair k} (f : (withIndex ι).obj R ⟶ P)
    (r : R) : ((univPoint hx ≫ sqZeroExt.map f).hom r).fst = f.alg r := by
  rw [univPoint_comp_sqZeroExt_map_apply, fst_add, fst_inl, fst_inr, add_zero]

/-- The second component of `u ≫ sqZeroExt.map f` at `x i` is `f.mod (e i)`. -/
theorem snd_univPoint_comp_sqZeroExt_map_coord {P : HodgePair k} (f : (withIndex ι).obj R ⟶ P)
    (i : ι) : ((univPoint hx ≫ sqZeroExt.map f).hom (x i)).snd = f.mod (Pi.single i 1) := by
  rw [univPoint_comp_sqZeroExt_map_apply, snd_univPoint_coord, snd_add, snd_inl, snd_inr,
    zero_add]
  rfl

/-- **The universal point represents `(A, M) ↦ Hom_k(R, A ⊕ M)`.** For formally étale
coordinates `x : ι → R` and every Hodge pair `P`, the map sending a morphism
`f : (R, R^ι) ⟶ P` to `u ≫ sqZeroExt.map f` is a bijection onto the `k`-algebra maps
`R → sqZeroExt.obj P`. -/
theorem univPoint_comp_sqZeroExt_map_bijective (P : HodgePair k) :
    Function.Bijective fun f : (withIndex ι).obj R ⟶ P ↦ univPoint hx ≫ sqZeroExt.map f := by
  refine ⟨fun f g hfg ↦ ?_, fun s ↦ ?_⟩
  · -- The first component recovers `f.alg`, and the values at the coordinates recover `f.mod`.
    have h (r : R) := congrArg (fun φ : R ⟶ sqZeroExt.obj P ↦ φ.hom r) hfg
    refine hom_ext ?_ fun i ↦ ?_
    · ext r
      exact (fst_univPoint_comp_sqZeroExt_map hx f r).symm.trans
        ((congrArg TrivSqZeroExt.fst (h r)).trans (fst_univPoint_comp_sqZeroExt_map hx g r))
    · exact (snd_univPoint_comp_sqZeroExt_map_coord hx f i).symm.trans
        ((congrArg TrivSqZeroExt.snd (h (x i))).trans
          (snd_univPoint_comp_sqZeroExt_map_coord hx g i))
  · -- Take `a = fst ∘ s` and the `a`-semilinear map with `e i ↦ snd (s (x i))`; compare lifts.
    set a : R →ₐ[k] P.baseAlg := (fstHom k P.baseAlg (P.Index → P.baseAlg)).comp s.hom
    set v : ι → P.Index → P.baseAlg := fun i ↦ (s.hom (x i)).snd
    let f : (withIndex ι).obj R ⟶ P := ⟨_root_.CommAlgCat.ofHom a,
      ((Pi.basisFun R ι).semilinearMapEquivFun P.baseAlg (a : R →+* P.baseAlg)).symm v⟩
    have hm (i : ι) : f.mod (Pi.single i 1) = v i :=
      (congrArg f.mod (Pi.basisFun_apply R ι i).symm).trans
        ((Pi.basisFun R ι).semilinearMapEquivFun_symm_apply_basis P.baseAlg _ v i)
    refine ⟨f, _root_.CommAlgCat.hom_ext ?_⟩
    refine (hx.existsUnique_algHom_trivSqZeroExt_aeval a v).unique ⟨?_, fun i ↦ ?_⟩
      ⟨rfl, fun i ↦ ?_⟩
    · ext r
      exact fst_univPoint_comp_sqZeroExt_map hx f r
    · refine TrivSqZeroExt.ext ((fst_univPoint_comp_sqZeroExt_map hx f (x i)).trans ?_)
        ((snd_univPoint_comp_sqZeroExt_map_coord hx f i).trans ?_)
      · simp only [fst_add, fst_inl, fst_inr, add_zero]; rfl
      · simp [hm]
    · ext <;>
        simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] <;>
        rfl

/-- `(R, R^ι)` with the universal point corepresents `P ↦ Hom_k(R, sqZeroExt.obj P)` on Hodge
pairs. -/
noncomputable def univPointCorepresentableBy :
    (sqZeroExt ⋙ coyoneda.obj (Opposite.op R)).CorepresentableBy ((withIndex ι).obj R) where
  homEquiv {P} := Equiv.ofBijective _ (univPoint_comp_sqZeroExt_map_bijective hx P)
  homEquiv_comp g f := by simp

/-- The corepresentation sends a morphism `f : (R, R^ι) ⟶ P` to `u ≫ sqZeroExt.map f`. -/
@[simp]
theorem univPointCorepresentableBy_homEquiv {P : HodgePair k} (f : (withIndex ι).obj R ⟶ P) :
    (univPointCorepresentableBy hx).homEquiv f = univPoint hx ≫ sqZeroExt.map f :=
  (rfl)

end TauCeti.CommAlgCat.HodgePair
