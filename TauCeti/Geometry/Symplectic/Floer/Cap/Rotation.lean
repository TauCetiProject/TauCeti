/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Algebra.Order.ToIntervalMod

/-!
# Rotating caps of loops

Rotating a loop `t ↦ f t`, for a `1`-periodic curve `f`, by an angle `θ` gives the loop
`t ↦ f (t + θ)`. The loops `t ↦ f (t + s θ)`, `s ∈ [0, 1]`, form a free homotopy between the two
(`TauCeti.Floer.rotationHomotopy`), an annulus which runs inside the curve `f`. Transport along it
turns a cap of the loop into a cap of the rotated loop. This file proves the two properties of this
rotation of caps from which one reads off how the caps glued along a pair of pants change when its
inputs are exchanged, an operation which turns the output loop by half a period.

* **Rotation commutes with transport.** If a second free homotopy of loops is at each time the first
  one rotated by `θ`, then rotating a cap and transporting it along the second gives the same cap as
  transporting it along the first and then rotating it
  (`TauCeti.Floer.SphericalCapClass.transportAlong_transportAlong_rotationHomotopy`). Both
  composites run through a family of loops over a square, along the two paths around its boundary.
* **Rotation by half a period exchanges glued caps.** The collared concatenation of two loops `a`
  and `b` based at one point, rotated by half a period, is that of `b` and `a`
  (`Path.collaredTrans_apply_eq_of_periodic`). The rotation carries the cap glued from
  caps of `a` and `b` to the one glued from the caps in the other order
  (`TauCeti.Floer.SphericalCapClass.transportAlong_rotationHomotopy_pantsGlue`). To see this, shrink
  the two caps to the base point: the class by which the two sides differ does not change, and
  vanishes for constant caps.

For a one-periodic orbit `x` of a vector field and the rotated orbit `x'(t) = x (t + θ)`, rotation
identifies the cap classes of `x` with those of `x'` (`TauCeti.Floer.OrbitCapClass.rotate`),
compatibly with recapping.

## Main definitions

* `TauCeti.Floer.rotationHomotopy`: the free homotopy of loops from a loop to the rotated loop.
* `TauCeti.Floer.OrbitCapClass.rotate`: the rotation of the cap classes of an orbit.

## Main results

* `TauCeti.Floer.RawCap.transportAlong_transportAlong_rotationHomotopy`,
  `TauCeti.Floer.SphericalCapClass.transportAlong_transportAlong_rotationHomotopy`: rotation
  commutes with transport along free homotopies of loops.
* `TauCeti.Floer.SphericalCapClass.transportAlong_rotationHomotopy_pantsGlue`: rotating a glued cap
  by half a period exchanges the glued caps.
* `TauCeti.Floer.OrbitCapClass.rotate_vsub_rotate`, `TauCeti.Floer.OrbitCapClass.rotate_vadd`,
  `TauCeti.Floer.OrbitCapClass.rotate_bijective`: rotation of the cap classes of an orbit is a
  bijection which preserves their differences and commutes with recapping.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, Section 3, on capped loops.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
-/

public section

noncomputable section

open Function Set ContinuousMap CategoryTheory AlgebraicTopology
open scoped unitInterval Topology.Homotopy

namespace TauCeti.Floer

section Homotopy

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- **The rotation of a loop as a free homotopy of loops.** For a continuous `1`-periodic curve `f`,
the free homotopy from the loop `t ↦ f t` to the loop `t ↦ f (t + θ)` which at the time `s` is the
loop `t ↦ f (t + s θ)`. The loops are given as paths `γ` and `γ'` with these values, so that the
homotopy can be used between loops whose base points are not `f 0` and `f θ` by definition. -/
def rotationHomotopy {f : ℝ → X} (hf : Continuous f) (hp : Periodic f 1) (θ : ℝ) {γ : Path x x}
    {γ' : Path y y} (hγ : ∀ t : I, γ t = f t) (hγ' : ∀ t : I, γ' t = f (t + θ)) :
    HomotopyWith γ.toContinuousMap γ'.toContinuousMap fun g ↦ g 0 = g 1 where
  toFun p := f (p.2 + p.1 * θ)
  continuous_toFun := by fun_prop
  map_zero_left t := by simp [hγ]
  map_one_left t := by simp [hγ']
  prop' s := by simpa [add_comm] using (hp (s * θ)).symm

@[simp]
theorem rotationHomotopy_apply {f : ℝ → X} (hf : Continuous f) (hp : Periodic f 1) (θ : ℝ)
    {γ : Path x x} {γ' : Path y y} (hγ : ∀ t : I, γ t = f t) (hγ' : ∀ t : I, γ' t = f (t + θ))
    (p : I × I) : rotationHomotopy hf hp θ hγ hγ' p = f (p.2 + p.1 * θ) :=
  (rfl)

/-- A continuous family of loops, as functions on `I` with equal values at `0` and `1`, extends to a
continuous family of `1`-periodic curves. -/
private theorem exists_continuous_periodic {g : I × I → X} (hg : Continuous g)
    (h : ∀ μ, g (μ, 0) = g (μ, 1)) :
    ∃ P : I → ℝ → X, (Continuous fun q : I × ℝ ↦ P q.1 q.2) ∧ (∀ μ, Periodic (P μ) 1) ∧
      ∀ μ (t : I), g (μ, t) = P μ t := by
  refine ⟨fun μ t ↦ g (μ, projIcc 0 1 zero_le_one (Int.fract t)), ?_, fun μ t ↦ by simp,
    fun μ t ↦ ?_⟩
  · exact ContinuousOn.comp_fract' (f := fun μ (t : ℝ) ↦ g (μ, projIcc 0 1 zero_le_one t))
      (hg.comp (f := fun q : I × ℝ ↦ (q.1, projIcc 0 1 zero_le_one q.2))
        (by fun_prop)).continuousOn fun μ ↦ by simpa using h μ
  · rcases t.property.2.lt_or_eq with ht | ht
    · simp only [Int.fract_eq_self.2 ⟨t.property.1, ht⟩, projIcc_val]
    · simp [show t = 1 from Subtype.ext ht, h]

omit [TopologicalSpace X] in
/-- Two `1`-periodic curves which agree on `[0, 1]` are equal. -/
private theorem eq_of_periodic {f g : ℝ → X} (hf : Periodic f 1) (hg : Periodic g 1)
    (h : ∀ t : I, f t = g t) (t : ℝ) : f t = g t :=
  congrFun (hf.eq_of_eqOn_Ico hg one_pos 0 fun t ht ↦
    h ⟨t, ht.1, by linarith [ht.2]⟩) t

namespace RawCap

/-- Transport of caps commutes with rotation, for free homotopies `F` and `F'` given by a continuous
family `G` of `1`-periodic curves and its rotation by `θ`. -/
private theorem transportAlong_transportAlong_rotationHomotopy_aux {G : I → ℝ → X}
    (hG : Continuous fun q : I × ℝ ↦ G q.1 q.2) (hp : ∀ s, Periodic (G s) 1) (θ : ℝ)
    {x' y' : X} {γ₀ : Path x x} {γ₁ : Path y y} {γ₀' : Path x' x'} {γ₁' : Path y' y'}
    {F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1}
    {F' : HomotopyWith γ₀'.toContinuousMap γ₁'.toContinuousMap fun g ↦ g 0 = g 1}
    (hF : ∀ s t : I, F (s, t) = G s t) (hF' : ∀ s t : I, F' (s, t) = G s (t + θ))
    (h₀ : ∀ t : I, γ₀ t = G 0 t) (h₀' : ∀ t : I, γ₀' t = G 0 (t + θ))
    (h₁ : ∀ t : I, γ₁ t = G 1 t) (h₁' : ∀ t : I, γ₁' t = G 1 (t + θ)) (D : RawCap γ₀) :
    transportAlong F' (transportAlong (rotationHomotopy
        (hG.comp (Continuous.prodMk_right 0)) (hp 0) θ h₀ h₀') D) =
      transportAlong (rotationHomotopy
        (hG.comp (Continuous.prodMk_right 1)) (hp 1) θ h₁ h₁') (transportAlong F D) := by
  -- Both composites follow the family `(s, r) ↦ G s (· + r θ)` over the square along the two
  -- paths around its boundary from `(0, 0)` to `(1, 1)`, which are homotopic in the square.
  let p : Path ((0, 0) : I × I) (1, 1) :=
    ((Path.refl 0).prod Path.id).trans (Path.id.prod (Path.refl 1))
  let p' : Path ((0, 0) : I × I) (1, 1) :=
    (Path.id.prod (Path.refl 0)).trans ((Path.refl 1).prod Path.id)
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨H⟩ : p.Homotopic p' := SimplyConnectedSpace.paths_homotopic p p'
  let Φ : I → HomotopyWith γ₀.toContinuousMap γ₁'.toContinuousMap fun g ↦ g 0 = g 1 := fun μ ↦
    { toFun q := G (H (μ, q.1)).1 (q.2 + (H (μ, q.1)).2 * θ)
      continuous_toFun := hG.comp (f := fun q : I × I ↦
        ((H (μ, q.1)).1, (q.2 : ℝ) + (H (μ, q.1)).2 * θ)) (by fun_prop)
      map_zero_left t := by simp [h₀]
      map_one_left t := by simp [h₁']
      prop' s := by simpa [add_comm] using (hp (H (μ, s)).1 ((H (μ, s)).2 * θ)).symm }
  have hΦ (μ : I) (q : I × I) : Φ μ q = G (H (μ, q.1)).1 (q.2 + (H (μ, q.1)).2 * θ) := rfl
  have hΦc : Continuous fun q : I × I × I ↦ Φ q.1 q.2 :=
    hG.comp (f := fun q : I × I × I ↦
      ((H (q.1, q.2.1)).1, (q.2.2 : ℝ) + (H (q.1, q.2.1)).2 * θ)) (by fun_prop)
  rw [← transportAlong_trans, ← transportAlong_trans]
  convert transportAlong_eq_of_continuous Φ hΦc D using 2
  · refine HomotopyWith.ext fun ⟨s, t⟩ ↦ ?_
    have hH : H (0, s) = p s := H.apply_zero s
    rw [hΦ, hH, HomotopyWith.trans_apply, Path.trans_apply]
    split_ifs <;> simp [hF']
  · refine HomotopyWith.ext fun ⟨s, t⟩ ↦ ?_
    have hH : H (1, s) = p' s := H.apply_one s
    rw [hΦ, hH, HomotopyWith.trans_apply, Path.trans_apply]
    split_ifs <;> simp [hF]

/-- **Transport of caps commutes with rotation.** Let `F` and `F'` be free homotopies of loops such
that the loop of `F'` at every time `s ∈ (0, 1)` is the loop of `F` at `s` rotated by `θ`: they are
`t ↦ g t` and `t ↦ g (t + θ)` for a `1`-periodic curve `g`. Then rotating a raw cap by `θ` and
transporting it along `F'` gives the same raw cap as transporting it along `F` and then rotating it
by `θ`. -/
theorem transportAlong_transportAlong_rotationHomotopy {x' y' : X} {γ₀ : Path x x} {γ₁ : Path y y}
    {γ₀' : Path x' x'} {γ₁' : Path y' y'}
    {F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1}
    {F' : HomotopyWith γ₀'.toContinuousMap γ₁'.toContinuousMap fun g ↦ g 0 = g 1} {θ : ℝ}
    (hF : ∀ s : I, (s : ℝ) ∈ Ioo 0 1 → ∃ g : ℝ → X, Periodic g 1 ∧ (∀ t : I, F (s, t) = g t) ∧
      ∀ t : I, F' (s, t) = g (t + θ))
    {f₀ f₁ : ℝ → X} (hf₀ : Continuous f₀) (hp₀ : Periodic f₀ 1) (h₀ : ∀ t : I, γ₀ t = f₀ t)
    (h₀' : ∀ t : I, γ₀' t = f₀ (t + θ)) (hf₁ : Continuous f₁) (hp₁ : Periodic f₁ 1)
    (h₁ : ∀ t : I, γ₁ t = f₁ t) (h₁' : ∀ t : I, γ₁' t = f₁ (t + θ)) (D : RawCap γ₀) :
    transportAlong F' (transportAlong (rotationHomotopy hf₀ hp₀ θ h₀ h₀') D) =
      transportAlong (rotationHomotopy hf₁ hp₁ θ h₁ h₁') (transportAlong F D) := by
  obtain ⟨G, hG, hp, hFG⟩ := exists_continuous_periodic F.continuous F.prop
  have hG₀ (t : ℝ) : G 0 t = f₀ t := eq_of_periodic (hp 0) hp₀
    (fun t ↦ by rw [← hFG, ← h₀]; simp) t
  have hG₁ (t : ℝ) : G 1 t = f₁ t := eq_of_periodic (hp 1) hp₁
    (fun t ↦ by rw [← hFG, ← h₁]; simp) t
  have hF' (s t : I) : F' (s, t) = G s (t + θ) := by
    rcases s.property.1.eq_or_lt with hs | hs
    · rw [show s = 0 from Subtype.ext hs.symm, hG₀, ← h₀']
      simp
    rcases s.property.2.eq_or_lt with hs' | hs'
    · rw [show s = 1 from Subtype.ext hs', hG₁, ← h₁']
      simp
    obtain ⟨g, hg, hFg, hF'g⟩ := hF s ⟨hs, hs'⟩
    rw [hF'g]
    exact eq_of_periodic hg (hp s) (fun t ↦ (hFg t).symm.trans (hFG s t)) _
  convert transportAlong_transportAlong_rotationHomotopy_aux hG hp θ hFG hF'
    (fun t ↦ (h₀ t).trans (hG₀ t).symm) (fun t ↦ (h₀' t).trans (hG₀ _).symm)
    (fun t ↦ (h₁ t).trans (hG₁ t).symm) (fun t ↦ (h₁' t).trans (hG₁ _).symm) D using 2
  · congr 1
    exact HomotopyWith.ext fun q ↦ (hG₀ _).symm
  · exact HomotopyWith.ext fun q ↦ (hG₁ _).symm

end RawCap

/-- For constant discs at one point, transporting the cap glued from them along a constant free
homotopy of loops gives the cap glued from them in the other order. -/
private theorem RawCap.transportAlong_pantsGlue_of_forall_apply_eq {a b : Path x x}
    {d : Path a (Path.refl x)} {e : Path b (Path.refl x)} (hd : ∀ r t, d r t = x)
    (he : ∀ r t, e r t = x)
    (F : HomotopyWith (a.collaredTrans b).toContinuousMap (b.collaredTrans a).toContinuousMap
      fun g ↦ g 0 = g 1) (hF : ∀ q, F q = x) :
    transportAlong F (pantsGlue (Groupoid.inv (Path.collaredTransHom a b))
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d))
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk e))) =
      pantsGlue (Groupoid.inv (Path.collaredTransHom b a))
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk e))
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d)) := by
  rw [pantsGlue_inv_collaredTransHom_fromPath_mk, pantsGlue_inv_collaredTransHom_fromPath_mk,
    transportAlong_fromPath_mk_eq_transportPath]
  -- Both sides are classes of paths of loops which are images of paths of loops in a point.
  let v : C(Unit, X) := ⟨fun _ ↦ x, continuous_const⟩
  let r₀ : Path (Path.refl ()) (Path.refl ()) := Path.refl _
  let G : HomotopyWith ((Path.refl ()).collaredTrans (Path.refl ())).toContinuousMap
      ((Path.refl ()).collaredTrans (Path.refl ())).toContinuousMap fun g ↦ g 0 = g 1 :=
    HomotopyWith.refl _ rfl
  have h (r t : I) := collaredPantsGluePath_apply_of_apply v (e₀' := r₀) (e₁' := r₀) he hd r t
  have h' (r t : I) := transportPath_apply_of_apply v (G := G) hF
    (collaredPantsGluePath_apply_of_apply v (e₀' := r₀) (e₁' := r₀) hd he) r t
  congr 2
  exact Path.ext (funext fun r ↦ Path.ext (funext fun t ↦ (h' r t).trans (h r t).symm))

end Homotopy

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {x : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}

/-- Transport of cap classes commutes with rotation: the statement of
`TauCeti.Floer.RawCap.transportAlong_transportAlong_rotationHomotopy` for cap classes. -/
theorem transportAlong_transportAlong_rotationHomotopy {x y x' y' : X} {γ₀ : Path x x}
    {γ₁ : Path y y} {γ₀' : Path x' x'} {γ₁' : Path y' y'}
    {F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1}
    {F' : HomotopyWith γ₀'.toContinuousMap γ₁'.toContinuousMap fun g ↦ g 0 = g 1} {θ : ℝ}
    (hF : ∀ s : I, (s : ℝ) ∈ Ioo 0 1 → ∃ g : ℝ → X, Periodic g 1 ∧ (∀ t : I, F (s, t) = g t) ∧
      ∀ t : I, F' (s, t) = g (t + θ))
    {f₀ f₁ : ℝ → X} (hf₀ : Continuous f₀) (hp₀ : Periodic f₀ 1) (h₀ : ∀ t : I, γ₀ t = f₀ t)
    (h₀' : ∀ t : I, γ₀' t = f₀ (t + θ)) (hf₁ : Continuous f₁) (hp₁ : Periodic f₁ 1)
    (h₁ : ∀ t : I, γ₁ t = f₁ t) (h₁' : ∀ t : I, γ₁' t = f₁ (t + θ))
    (q : SphericalCapClass ω c γ₀) :
    transportAlong F' (transportAlong (rotationHomotopy hf₀ hp₀ θ h₀ h₀') q) =
      transportAlong (rotationHomotopy hf₁ hp₁ θ h₁ h₁') (transportAlong F q) := by
  obtain ⟨D, rfl⟩ := mk_surjective q
  simp only [transportAlong_mk]
  rw [RawCap.transportAlong_transportAlong_rotationHomotopy hF hf₀ hp₀ h₀ h₀' hf₁ hp₁ h₁ h₁']

/-- The statement of `TauCeti.Floer.SphericalCapClass.transportAlong_rotationHomotopy_pantsGlue` for
the caps `d 0` and `e 0` of the loops `a 0` and `b 0`, which are joined to constant discs by
continuous families of caps `d μ` and `e μ` of loops `a μ` and `b μ`. -/
private theorem transportAlong_rotationHomotopy_pantsGlue_aux {a b : I → Path x x}
    (ha : Continuous ↿a) (hb : Continuous ↿b) (d : ∀ μ, Path (a μ) (Path.refl x))
    (hd : Continuous ↿fun v : I × I ↦ d v.1 v.2) (e : ∀ μ, Path (b μ) (Path.refl x))
    (he : Continuous ↿fun v : I × I ↦ e v.1 v.2) (hd₁ : ∀ r t, d 1 r t = x)
    (he₁ : ∀ r t, e 1 r t = x) {f : ℝ → X} (hf : Continuous f) (hp : Periodic f 1)
    (hab : ∀ t : I, (a 0).collaredTrans (b 0) t = f t)
    (hba : ∀ t : I, (b 0).collaredTrans (a 0) t = f (t + 1 / 2)) :
    transportAlong (rotationHomotopy hf hp (1 / 2) hab hba)
        (pantsGlue (Groupoid.inv (Path.collaredTransHom (a 0) (b 0)))
          (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d 0))))
          (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e 0))))) =
      pantsGlue (Groupoid.inv (Path.collaredTransHom (b 0) (a 0)))
        (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e 0))))
        (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d 0)))) := by
  -- The loops and their caps shrink to constant ones along the family, so the rotated glued caps
  -- and the caps glued in the other order, which differ by a constant class, are equal.
  obtain ⟨g, hg, hgE⟩ := RawCap.exists_continuous_pantsGlue_inv_collaredTransHom
    (z := fun _ ↦ x) ha hb d hd e he
  obtain ⟨g', hg', hgE'⟩ := RawCap.exists_continuous_pantsGlue_inv_collaredTransHom
    (z := fun _ ↦ x) hb ha e he d hd
  obtain ⟨P, hPc, hPp, hPab⟩ := exists_continuous_periodic
    (g := fun q : I × I ↦ (a q.1).collaredTrans (b q.1) q.2)
    ((hg.comp (f := fun q : I × I ↦ (q.1, 0, q.2)) (by fun_prop)).congr fun q ↦ by simp)
    fun μ ↦ by simp
  let R : ∀ μ, HomotopyWith ((a μ).collaredTrans (b μ)).toContinuousMap
      ((b μ).collaredTrans (a μ)).toContinuousMap fun g ↦ g 0 = g 1 := fun μ ↦
    rotationHomotopy (hPc.comp (Continuous.prodMk_right μ)) (hPp μ) (1 / 2) (hPab μ)
      (Path.collaredTrans_apply_eq_of_periodic (hPp μ) (hPab μ))
  have hRc : Continuous fun q : I × I × I ↦ R q.1 q.2 :=
    hPc.comp (f := fun q : I × I × I ↦ (q.1, (q.2.2 : ℝ) + q.2.1 * (1 / 2))) (by fun_prop)
  have hR₀ : rotationHomotopy hf hp (1 / 2) hab hba = R 0 := HomotopyWith.ext fun q ↦ by
    simp only [R, rotationHomotopy_apply]
    exact (eq_of_periodic (hPp 0) hp (fun t ↦ (hPab 0 t).symm.trans (hab t)) _).symm
  obtain ⟨k, hk, hkE⟩ := RawCap.exists_continuous_transportAlong_fromPath_mk g hg R hRc
  have key := mk_vsub_mk_eq_of_continuous (ω := ω) (c := c) g' k hg'
    (hk.comp (f := fun q : I × I × I ↦ ((q.1, q.2.1), q.2.2)) (by fun_prop))
  rw [← hkE, ← hkE, ← hgE, ← hgE, ← hgE', ← hgE'] at key
  -- At the end of the family the loops, their caps and the rotation are constant.
  have hc {a : Path x x} {d : Path a (Path.refl x)} (hd : ∀ r t, d r t = x) : a = Path.refl x :=
    Path.ext (funext fun t ↦ by simpa using hd 0 t)
  have hR₁ (q : I × I) : R 1 q = x := eq_of_periodic (hPp 1) (g := fun _ ↦ x) (fun _ ↦ rfl)
    (fun t ↦ by rw [← hPab, hc hd₁, hc he₁, Path.collaredTrans_refl, Path.refl_apply]) _
  rw [RawCap.transportAlong_pantsGlue_of_forall_apply_eq hd₁ he₁ (R 1) hR₁,
    SphericalCapClass.vsub_self, SphericalCapClass.vsub_eq_zero_iff_eq] at key
  rw [hR₀, pantsGlue_mk, pantsGlue_mk, transportAlong_mk]
  exact key

/-- **Rotating a glued cap by half a period exchanges the glued caps.** Let the `1`-periodic curve
`f` run along the collared concatenation of the loops `a` and `b`, so that `t ↦ f (t + 1/2)` runs
along that of `b` and `a` (`Path.collaredTrans_apply_eq_of_periodic`). Then the rotation by
half a period carries the cap class glued from cap classes `qa` of `a` and `qb` of `b` to the one
glued from `qb` and `qa`. -/
theorem transportAlong_rotationHomotopy_pantsGlue {a b : Path x x} {f : ℝ → X}
    (hf : Continuous f) (hp : Periodic f 1) (hab : ∀ t : I, a.collaredTrans b t = f t)
    (hba : ∀ t : I, b.collaredTrans a t = f (t + 1 / 2))
    (qa : SphericalCapClass ω c a) (qb : SphericalCapClass ω c b) :
    transportAlong (rotationHomotopy hf hp (1 / 2) hab hba)
        (pantsGlue (Groupoid.inv (Path.collaredTransHom a b)) qa qb) =
      pantsGlue (Groupoid.inv (Path.collaredTransHom b a)) qb qa := by
  obtain ⟨Da, rfl⟩ := mk_surjective qa
  obtain ⟨Db, rfl⟩ := mk_surjective qb
  induction Da using Path.Homotopic.Quotient.ind with | mk d =>
  induction Db using Path.Homotopic.Quotient.ind with | mk e =>
  -- The loops `d μ` of the disc `d` bound the discs `r ↦ d ((1 - r) μ + r)`.
  let T {a : Path x x} (d : Path a (Path.refl x)) (μ : I) : Path (d μ) (Path.refl x) :=
    { toFun r := d (Set.Icc.convexComb μ 1 r)
      continuous_toFun := d.continuous.comp (Set.Icc.continuous_convexComb_prod.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      source' := by simp
      target' := by simp }
  have hdc {a : Path x x} (d : Path a (Path.refl x)) : Continuous ↿(d : I → Path x x) :=
    Path.continuous_uncurry_iff.2 d.continuous
  have hT {a : Path x x} (d : Path a (Path.refl x)) :
      Continuous ↿fun v : I × I ↦ T d v.1 v.2 :=
    (hdc d).comp (f := fun q : (I × I) × I ↦ (Set.Icc.convexComb q.1.1 1 q.1.2, q.2))
      ((Set.Icc.continuous_convexComb_prod.comp (continuous_fst.fst.prodMk
        (continuous_const.prodMk continuous_fst.snd))).prodMk continuous_snd)
  have hT₁ {a : Path x x} (d : Path a (Path.refl x)) (r t : I) : T d 1 r t = x := by
    simp [T]
  have key := transportAlong_rotationHomotopy_pantsGlue_aux (ω := ω) (c := c) (hdc d) (hdc e)
    (T d) (hT d) (T e) (hT e) (hT₁ d) (hT₁ e) hf hp (by simpa using hab) (by simpa using hba)
  -- The loops `d 0` and `e 0` are `a` and `b`, but not by definition.
  have gen {a' b' : Path x x} (ha : a' = a) (hb : b' = b) {d' : Path a' (Path.refl x)}
      {e' : Path b' (Path.refl x)} (hd : ∀ r, d' r = d r) (he : ∀ r, e' r = e r)
      (hab' : ∀ t : I, a'.collaredTrans b' t = f t)
      (hba' : ∀ t : I, b'.collaredTrans a' t = f (t + 1 / 2))
      (h : transportAlong (rotationHomotopy hf hp (1 / 2) hab' hba')
          (pantsGlue (Groupoid.inv (Path.collaredTransHom a' b'))
            (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d')))
            (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk e')))) =
        pantsGlue (Groupoid.inv (Path.collaredTransHom b' a'))
          (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk e')))
          (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d')))) :
      transportAlong (rotationHomotopy hf hp (1 / 2) hab hba)
          (pantsGlue (Groupoid.inv (Path.collaredTransHom a b))
            (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d)))
            (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk e)))) =
        pantsGlue (Groupoid.inv (Path.collaredTransHom b a))
          (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk e)))
          (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d))) := by
    subst ha hb
    obtain rfl : d' = d := Path.ext (funext hd)
    obtain rfl : e' = e := Path.ext (funext he)
    exact h
  exact gen d.source e.source (fun r ↦ by simp [T]) (fun r ↦ by simp [T]) _ _ key

end SphericalCapClass

/-! ### Rotating the cap classes of an orbit -/

namespace OrbitCapClass

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓘 : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {V V' : ℝ → (x : M) → TangentSpace 𝓘 x}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {x : contractiblePeriodicSolutions V 1} {x' : contractiblePeriodicSolutions V' 1} {θ : ℝ}

/-- **The rotation of the cap classes of an orbit.** Let `x'` be the orbit `x` rotated by `θ`,
`x'(t) = x (t + θ)`, for instance as a solution of the field `t ↦ V (t + θ)`
(`TauCeti.comp_add_right_mem_contractiblePeriodicSolutions`). A cap class of `x` gives a cap class
of `x'`, by gluing to it the annulus which the loops `t ↦ x (t + s θ)`, `s ∈ [0, 1]`, trace on `x`
(`TauCeti.Floer.rotationHomotopy`). -/
def rotate (hx : ∀ t, x'.val t = x.val (t + θ)) (q : OrbitCapClass ω c x) : OrbitCapClass ω c x' :=
  toSphericalCapClass.symm (SphericalCapClass.transportAlong
    (rotationHomotopy
      (continuous_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset x.property))
      (periodic_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset x.property)) θ
      (orbitLoop_apply x) fun t ↦ (orbitLoop_apply x' t).trans (hx t))
    (toSphericalCapClass q))

/-- The rotated cap class of an orbit, as a cap class of its loop. -/
theorem toSphericalCapClass_rotate (hx : ∀ t, x'.val t = x.val (t + θ))
    (q : OrbitCapClass ω c x) :
    toSphericalCapClass (rotate hx q) = SphericalCapClass.transportAlong
      (rotationHomotopy
        (continuous_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset x.property))
        (periodic_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset x.property)) θ
        (orbitLoop_apply x) fun t ↦ (orbitLoop_apply x' t).trans (hx t))
      (toSphericalCapClass q) :=
  Equiv.apply_symm_apply _ _

/-- Rotation preserves the class of the period group by which two cap classes differ. -/
@[simp]
theorem rotate_vsub_rotate (hx : ∀ t, x'.val t = x.val (t + θ)) (q' q : OrbitCapClass ω c x) :
    rotate hx q' -ᵥ rotate hx q = q' -ᵥ q := by
  rw [vsub_def, vsub_def, toSphericalCapClass_rotate, toSphericalCapClass_rotate,
    SphericalCapClass.transportAlong_vsub_transportAlong]

/-- Rotation is a bijection from the cap classes of an orbit to those of the rotated orbit. -/
theorem rotate_bijective (hx : ∀ t, x'.val t = x.val (t + θ)) :
    Bijective (rotate (ω := ω) (c := c) hx) :=
  toSphericalCapClass.symm.bijective.comp
    ((SphericalCapClass.transportAlong_bijective _).comp toSphericalCapClass.bijective)

/-- Rotation commutes with recapping. -/
@[simp]
theorem rotate_vadd [PathConnectedSpace M] (hx : ∀ t, x'.val t = x.val (t + θ))
    (B : SphericalPeriodGroup ω c) (q : OrbitCapClass ω c x) :
    rotate hx (B +ᵥ q) = B +ᵥ rotate hx q :=
  toSphericalCapClass.injective (by
    simp only [toSphericalCapClass_rotate, toSphericalCapClass_vadd,
      SphericalCapClass.transportAlong_vadd])

end OrbitCapClass

end TauCeti.Floer
