/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.Category.CommAlgCat.HodgePair
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.RingTheory.Etale.Coordinates

/-!
# The universal point of an étale chart on Hodge pairs

Let `R` be a `k`-algebra with coordinates `x : ι → R` that are étale, in the sense that
`MvPolynomial.aeval x : k[X_i] → R` is formally étale. Maps out of `R` then lift uniquely along the
square-zero extension `R ⊕ R^ι → R` once the images of the `x i` are prescribed. The lift of the
identity with `x i ↦ (x i, e i)` is the *universal point* `u : R → R ⊕ R^ι`, and the Hodge pair
`(R, R^ι)` together with `u` represents the functor `(A, M) ↦ Hom_k(R, A ⊕ M)` on Hodge pairs:
every `k`-algebra map `R → A ⊕ A^κ` is `u` followed by `sqZeroExt.map f` for exactly one
morphism `f : (R, R^ι) ⟶ (A, A^κ)`. The second component of `u` is the universal derivation
`dx_i ↦ e_i`.

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair.existsUnique_lift_sqZeroExt`: the unique lift of a `k`-algebra
  map `R → A` to `R → A ⊕ A^κ` with prescribed second components at the coordinates.
* `TauCeti.CommAlgCat.HodgePair.univPoint`: the universal point `u : R → R ⊕ R^ι`, with
  `fst_univPoint`, `univPoint_coord` and `snd_univPoint_coord`.
* `TauCeti.CommAlgCat.HodgePair.univPoint_comp_sqZeroExt_map_apply`: the point
  `u ≫ sqZeroExt.map f` attached to a morphism `f : (R, R^ι) ⟶ P`, with
  `fst_univPoint_comp_sqZeroExt_map` and `snd_univPoint_comp_sqZeroExt_map_coord`.
* `TauCeti.CommAlgCat.HodgePair.bijective_univPoint_comp_sqZeroExt_map`: `(R, R^ι)` with `u`
  represents `(A, M) ↦ Hom_k(R, A ⊕ M)` on Hodge pairs.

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

variable {k : Type u} [CommRing k] {R : _root_.CommAlgCat.{u} k} {ι : Type u} {x : ι → R}

/-- **Lifting along square-zero extensions.** If `aeval x : k[X_i] → R` is formally étale, every
`k`-algebra map `ζ : R → A` has exactly one lift `s : R → A ⊕ A^κ` along the projection with
prescribed second components `s (x i) = (ζ (x i), v i)`. -/
theorem existsUnique_lift_sqZeroExt (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    {A : Type u} [CommRing A] [Algebra k A] {κ : Type u} (ζ : R →ₐ[k] A) (v : ι → κ → A) :
    ∃! s : R →ₐ[k] TrivSqZeroExt A (κ → A), (fstHom k A (κ → A)).comp s = ζ ∧
      ∀ i, s (x i) = inl (ζ (x i)) + inr (v i) := by
  have hker : RingHom.ker (fstHom k A (κ → A)).toRingHom = kerIdeal A (κ → A) := by
    ext y
    simp [kerIdeal]
  refine hx.existsUnique_algHom_aeval (fun a ↦ ⟨inl a, fst_inl (κ → A) a⟩)
    ⟨2, hker ▸ kerIdeal_sq _ _⟩ ζ _ fun i ↦ ?_
  simp only [fstHom_apply, fst_add, fst_inl, fst_inr, add_zero]

variable [Fintype ι] [LinearOrder ι] (hx : (aeval (R := k) x).toRingHom.FormallyEtale)

/-- The **universal point** `u : R → R ⊕ R^ι` of formally étale coordinates `x : ι → R`: the lift
of the identity of `R` with `u (x i) = (x i, e i)`. -/
noncomputable def univPoint : R ⟶ sqZeroExt.obj ((withIndex ι).obj R) :=
  _root_.CommAlgCat.ofHom (existsUnique_lift_sqZeroExt hx (AlgHom.id k R)
    (fun i ↦ Pi.single i 1)).exists.choose

/-- The universal point lifts the identity: its first component is the identity of `R`. -/
theorem fst_univPoint (r : R) : ((univPoint hx).hom r).fst = r :=
  DFunLike.congr_fun (existsUnique_lift_sqZeroExt hx (AlgHom.id k R)
    (fun i ↦ Pi.single i 1)).exists.choose_spec.1 r

/-- The universal point sends the coordinate `x i` to `(x i, e i)`. -/
theorem univPoint_coord (i : ι) :
    (univPoint hx).hom (x i) = inl (x i) + inr (Pi.single i 1) :=
  (existsUnique_lift_sqZeroExt hx (AlgHom.id k R) (fun i ↦ Pi.single i 1)).exists.choose_spec.2 i

/-- The second component of the universal point at the coordinate `x i` is the basis vector
`e i`. -/
theorem snd_univPoint_coord (i : ι) : ((univPoint hx).hom (x i)).snd = Pi.single i 1 := by
  have h := congrArg TrivSqZeroExt.snd ((existsUnique_lift_sqZeroExt hx (AlgHom.id k R)
    (fun i ↦ Pi.single i 1)).exists.choose_spec.2 i)
  simp only [snd_add, snd_inl, snd_inr, zero_add] at h
  exact h

/-- Composing the universal point with `sqZeroExt.map f` gives `r ↦ (f.alg r, f.mod (u r).2)`. -/
theorem univPoint_comp_sqZeroExt_map_apply {P : HodgePair k} (f : (withIndex ι).obj R ⟶ P)
    (r : R) : (univPoint hx ≫ sqZeroExt.map f).hom r =
      inl (f.alg r) + inr (f.mod ((univPoint hx).hom r).snd) := by
  rw [_root_.CommAlgCat.hom_comp, AlgHom.comp_apply]
  erw [sqZeroExt_map_hom_apply]
  rw [fst_univPoint]

/-- The first component of `u ≫ sqZeroExt.map f` is `f.alg`. -/
theorem fst_univPoint_comp_sqZeroExt_map {P : HodgePair k} (f : (withIndex ι).obj R ⟶ P)
    (r : R) : ((univPoint hx ≫ sqZeroExt.map f).hom r).fst = f.alg r := by
  rw [univPoint_comp_sqZeroExt_map_apply]
  change (inl (f.alg r) + inr _ : TrivSqZeroExt P.baseAlg (P.Index → P.baseAlg)).fst = _
  rw [fst_add, fst_inl, fst_inr, add_zero]

/-- The second component of `u ≫ sqZeroExt.map f` at `x i` is `f.mod (e i)`. -/
theorem snd_univPoint_comp_sqZeroExt_map_coord {P : HodgePair k} (f : (withIndex ι).obj R ⟶ P)
    (i : ι) : ((univPoint hx ≫ sqZeroExt.map f).hom (x i)).snd = f.mod (Pi.single i 1) := by
  rw [univPoint_comp_sqZeroExt_map_apply, snd_univPoint_coord]
  change (inl _ + inr (f.mod (Pi.single i 1)) :
    TrivSqZeroExt P.baseAlg (P.Index → P.baseAlg)).snd = _
  rw [snd_add, snd_inl, snd_inr, zero_add]

/-- **The universal point represents `(A, M) ↦ Hom_k(R, A ⊕ M)`.** For formally étale
coordinates `x : ι → R` and every Hodge pair `P`, the map sending a morphism
`f : (R, R^ι) ⟶ P` to `u ≫ sqZeroExt.map f` is a bijection onto the `k`-algebra maps
`R → P ⊕ P^κ`. -/
theorem bijective_univPoint_comp_sqZeroExt_map (P : HodgePair k) :
    Function.Bijective fun f : (withIndex ι).obj R ⟶ P ↦ univPoint hx ≫ sqZeroExt.map f := by
  refine ⟨fun f g hfg ↦ ?_, fun s ↦ ?_⟩
  · -- The first component recovers `f.alg`, and the values at the coordinates recover `f.mod`.
    have h (r : R) := congrArg (fun φ : R ⟶ _ ↦ φ.hom r) hfg
    refine hom_ext ?_ fun i ↦ ?_
    · ext r
      exact (fst_univPoint_comp_sqZeroExt_map hx f r).symm.trans
        ((congrArg TrivSqZeroExt.fst (h r)).trans (fst_univPoint_comp_sqZeroExt_map hx g r))
    · exact (snd_univPoint_comp_sqZeroExt_map_coord hx f i).symm.trans
        ((congrArg TrivSqZeroExt.snd (h (x i))).trans
          (snd_univPoint_comp_sqZeroExt_map_coord hx g i))
  · -- Take `a = fst ∘ s` and `m (w) = ∑ᵢ a (w i) • snd (s (x i))`, and compare lifts.
    set a : R →ₐ[k] P.baseAlg := (fstHom k P.baseAlg (P.Index → P.baseAlg)).comp s.hom
    set v : ι → P.Index → P.baseAlg := fun i ↦ (s.hom (x i)).snd
    let m : (ι → R) →ₛₗ[(a : R →+* P.baseAlg)] (P.Index → P.baseAlg) :=
      { toFun w := ∑ i, a (w i) • v i
        map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
        map_smul' c w := by simp [mul_smul, Finset.smul_sum] }
    let f : (withIndex ι).obj R ⟶ P := ⟨_root_.CommAlgCat.ofHom a, m⟩
    have hm (i : ι) : f.mod (Pi.single i 1) = v i := by
      change ∑ j, a ((Pi.single i 1 : ι → R) j) • v j = v i
      simp [Pi.single_apply, apply_ite, ite_smul]
    refine ⟨f, _root_.CommAlgCat.hom_ext ?_⟩
    refine (existsUnique_lift_sqZeroExt hx a v).unique ⟨?_, fun i ↦ ?_⟩ ⟨rfl, fun i ↦ ?_⟩
    · ext r
      exact fst_univPoint_comp_sqZeroExt_map hx f r
    · refine TrivSqZeroExt.ext ((fst_univPoint_comp_sqZeroExt_map hx f (x i)).trans ?_)
        ((snd_univPoint_comp_sqZeroExt_map_coord hx f i).trans ?_)
      · simp only [fst_add, fst_inl, fst_inr, add_zero]; rfl
      · simp [hm]
    · ext <;>
        simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] <;>
        rfl

end TauCeti.CommAlgCat.HodgePair
