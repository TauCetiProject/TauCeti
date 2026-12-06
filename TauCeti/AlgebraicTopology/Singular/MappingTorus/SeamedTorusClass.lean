/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ParameterTorus
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.SweptTorus
public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Topology.MappingTorus.Symm

/-!
# Torus classes of loops of seamed paths

Let `φ : F ≃ₜ F` be a homeomorphism with mapping torus `Y_φ`. A `φ`-seamed path `γ`, a path with
`γ 1 = φ (γ 0)`, is a section of the projection `Y_φ → S¹`
(`TauCeti.SeamedPath.sectionHomeomorph`), and so a free loop of `Y_φ`
(`TauCeti.SeamedPath.sectionLoop`). A loop `s ↦ γ_s` of seamed paths therefore sweeps out the torus
`(t, s) ↦ mk φ (γ_s t) t` in the mapping torus. This is a torus in `Y_φ`, not in general the image
of a torus or of a sphere in `F`.

The **torus class** of a loop of seamed paths (`TauCeti.SeamedPath.torusClassHom`) is the class of
this torus in `H₂(Y_φ; ℤ)`: the torus class `TauCeti.freeLoopTorusClassHom` of the loop of free
loops `s ↦ sectionLoop φ γ_s`. It is a homomorphism on the fundamental group of the space of
seamed paths. In the Floer theory of a symplectomorphism `φ`, whose configuration space is the
space of `φ`-seamed paths, the symplectic area and the first Chern number are evaluated on these
classes; they play the role that the classes of spheres play for the contractible free loops of
Hamiltonian Floer theory.

The torus class is defined through cubical chains. It is the push-forward of the class
`[S¹] × [S¹]` of the parameter torus (`TauCeti.addCircleProdFundamentalClass 1 1`) along the swept
torus `(t, s) ↦ mk φ (γ_s t) t` of any circle `s ↦ γ_s` of seamed paths tracing the loop, with no
sign (`TauCeti.SeamedPath.torusClassHom_ofMul_mk_eq_singularHomologyMap`), by the corresponding
statement for loops of free loops
(`TauCeti.freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap`). Every loop is traced by such a
circle, so the group of torus classes at `γ` consists of the classes of the tori swept out by
circles of seamed paths through `γ`
(`TauCeti.SeamedPath.exists_torusClassHom_eq_singularHomologyMap`).
With the Wang boundary of swept tori
(`TauCeti.SeamedPath.torusWangSign_smul_wangδ_singularHomologyMap_sectionFamily_comp_prodSwap`),
the mapping-torus boundary of the torus class of a loop is the class of its loop of start points:
`ε • ∂ [(t, s) ↦ mk φ (γ_s t) t] = [s ↦ γ_s(0)]`
(`TauCeti.SeamedPath.torusWangSign_smul_wangδ_torusClassHom_ofMul_mk`).

Reversing time, `γ ↦ γ(1 - ·)`, turns `φ`-seamed paths into `φ⁻¹`-seamed paths
(`TauCeti.SeamedPath.symmHomeomorph`), and the mapping tori of `φ` and `φ⁻¹` are homeomorphic by
`[x, t] ↦ [x, 1 - t]` (`TauCeti.MappingTorus.symmHomeomorph`). A reversed loop of seamed paths
sweeps out the image of the torus swept out by the loop, with the circle coordinate of the sections
reversed, so its torus class is minus the image of the torus class of the loop
(`TauCeti.SeamedPath.torusClassHom_symm_ofMul_map_symmHomeomorph`). This is the sign by which the
periods of the Floer theory of `φ⁻¹` are read from those of `φ`.

Reflecting the loop coordinate, `s ↦ γ_{-s}`, is a different operation. In the Floer theory of a
symplectomorphism it relates two sign conventions for cylinders `u(s, t)`: the reflection
`v(s, t) = u(-s, t)` exchanges the Floer equations of an almost complex structure and of its
negative, and the two conventions read swept tori on differently ordered parameter tori. The
reflected loop, read with its loop coordinate first as `(s, t) ↦ mk φ (γ_{-s} t) t`, sweeps
exactly the torus class of the loop, read with the circle coordinate first
(`TauCeti.SeamedPath.singularHomologyMap_sectionFamily_comp_neg_eq_torusClassHom`): the two
parametrizations differ by the quarter turn `(s, t) ↦ (t, -s)` of the parameter torus, of
Jacobian determinant `+1`, which preserves its class
(`TauCeti.singularHomologyMap_prodSwap_comp_prodMap_neg_addCircleProdFundamentalClass`). Read with
the circle coordinate first, as `(t, s) ↦ mk φ (γ_{-s} t) t`, the reflected loop sweeps minus the
torus class, since `(t, s) ↦ (t, -s)` reverses the orientation:
`TauCeti.SeamedPath.singularHomologyMap_sectionFamily_comp_neg_comp_prodSwap_eq_neg_torusClassHom`.

## Main definitions

* `TauCeti.SeamedPath.torusClassHom φ γ`: the torus class `π₁(SeamedPath φ, γ) → H₂(Y_φ; ℤ)` of
  loops of `φ`-seamed paths.

## Main results

* `TauCeti.SeamedPath.torusClassHom_ofMul_mk_eq_singularHomologyMap`: the torus class of a loop of
  seamed paths is the push-forward of the class of the parameter torus along the torus it sweeps
  out.
* `TauCeti.SeamedPath.exists_torusClassHom_eq_singularHomologyMap`: every torus class is the class
  of a torus swept out by a circle of seamed paths.
* `TauCeti.SeamedPath.torusClassHom_ofMul_mk_eq_zsmul_of_apply_add`: traversing a periodic seamed
  map `n` times multiplies its torus class by `n`.
* `TauCeti.SeamedPath.torusClassHom_eq_multiplicity_smul`: the torus class of a closed seamed loop
  is its multiplicity times the class of the underlying simple loop.
* `TauCeti.SeamedPath.torusWangSign_smul_wangδ_torusClassHom_ofMul_mk`: the mapping-torus boundary
  of the torus class of a loop of seamed paths is the class of its loop of start points.
* `TauCeti.SeamedPath.torusClassHom_symm_ofMul_map_symmHomeomorph`: reversing time in a loop of
  seamed paths negates its torus class, read through `Y_φ ≃ₜ Y_{φ⁻¹}`.
* `TauCeti.SeamedPath.singularHomologyMap_sectionFamily_comp_neg_eq_torusClassHom`:
  the reflected loop, read loop coordinate first, sweeps the torus class of the loop.
* The reflected loop, read circle coordinate first, sweeps minus the torus class of the loop:
  `TauCeti.SeamedPath.singularHomologyMap_sectionFamily_comp_neg_comp_prodSwap_eq_neg_torusClassHom`

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* S. Dostoglou and D. A. Salamon, *Self-dual instantons and holomorphic curves*, Ann. of Math. 139
  (1994), 581–640.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Topology.Homotopy

namespace TauCeti.SeamedPath

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)

/-- **The torus class of a loop of seamed paths**: the homomorphism
`π₁(SeamedPath φ, γ) → H₂(Y_φ; ℤ)` sending a loop `s ↦ γ_s` of `φ`-seamed paths at `γ` to the class
of the torus `(t, s) ↦ mk φ (γ_s t) t` that it sweeps out in the mapping torus. It is the torus
class `TauCeti.freeLoopTorusClassHom` of the loop of free loops `s ↦ sectionLoop φ γ_s`. -/
def torusClassHom (γ : SeamedPath φ) :
    Additive (HomotopyGroup (Fin 1) (SeamedPath φ) γ) →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (MappingTorus φ)) :=
  (freeLoopTorusClassHom (MappingTorus φ) (sectionLoop φ γ)).comp
    (HomotopyGroup.mapHom (sectionLoop φ) rfl).toAdditive

/-- The torus class of a loop of seamed paths is the torus class of its loop of free loops of the
mapping torus. -/
theorem torusClassHom_apply (γ : SeamedPath φ)
    (a : Additive (HomotopyGroup (Fin 1) (SeamedPath φ) γ)) :
    torusClassHom φ γ a =
      freeLoopTorusClassHom (MappingTorus φ) (sectionLoop φ γ)
        (Additive.ofMul (HomotopyGroup.map (sectionLoop φ) rfl a.toMul)) :=
  (rfl)

/-- The free loop of the section of a seamed path sweeps the section: the torus swept out by the
circle of free loops `s ↦ sectionLoop φ (ℓ s)` is the family of sections of `ℓ`, read with the
circle coordinate `t` of the sections first. -/
theorem freeLoopTorusMap_sectionLoop_comp (ℓ : C(UnitAddCircle, SeamedPath φ)) :
    freeLoopTorusMap ((sectionLoop φ).comp ℓ) =
      (sectionFamily φ ℓ).comp ContinuousMap.prodSwap := by
  ext ⟨t, s⟩
  simp [sectionLoop_apply]

/-- **The torus class of a loop of seamed paths is the class of the torus it sweeps out.** Let `p`
be a loop of `φ`-seamed paths at `γ`, and let `ℓ : S¹ → SeamedPath φ` be the same loop
parametrized by the circle, `ℓ [t] = p t`. Then the torus class of `p` is the push-forward of the
class `[S¹] × [S¹]` of the parameter torus `(t, s)` along the swept torus
`(t, s) ↦ mk φ (ℓ s t) t`. -/
theorem torusClassHom_ofMul_mk_eq_singularHomologyMap {γ : SeamedPath φ}
    (p : Ω^ (Fin 1) (SeamedPath φ) γ) (ℓ : C(UnitAddCircle, SeamedPath φ))
    (hℓ : ∀ t : unitInterval, ℓ (t : ℝ) = p (fun _ ↦ t)) :
    torusClassHom φ γ (Additive.ofMul ⟦p⟧) =
      ContinuousMap.singularHomologyMap ℤ 2 ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1) := by
  rw [torusClassHom_apply, ← freeLoopTorusMap_sectionLoop_comp]
  -- The image of the class of `p` in the free loops of the mapping torus is the class of the image
  -- of `p` (`HomotopyGroup.map_mk`, by definition).
  exact freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap (GenLoop.map (sectionLoop φ) rfl p)
    ((sectionLoop φ).comp ℓ) fun t ↦ by rw [ContinuousMap.comp_apply, hℓ, GenLoop.map_apply]

/-- **Every torus class of seamed paths is swept out by a circle of seamed paths.** Every element
of `π₁(SeamedPath φ, γ)` has the torus class of the torus `(t, s) ↦ mk φ (ℓ s t) t` swept out by
some circle `ℓ` of seamed paths through `ℓ [0] = γ`. -/
theorem exists_torusClassHom_eq_singularHomologyMap {γ : SeamedPath φ}
    (a : Additive (HomotopyGroup (Fin 1) (SeamedPath φ) γ)) :
    ∃ ℓ : C(UnitAddCircle, SeamedPath φ), ℓ ((0 : ℝ) : UnitAddCircle) = γ ∧
      torusClassHom φ γ a =
        ContinuousMap.singularHomologyMap ℤ 2 ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap)
          (addCircleProdFundamentalClass 1 1) := by
  induction a using Additive.rec with | ofMul a =>
  induction a using Quotient.inductionOn with | h p =>
  obtain ⟨ℓ, hℓ⟩ := GenLoop.exists_unitAddCircle_apply_eq p
  exact ⟨ℓ, (hℓ 0).trans (GenLoop.boundary p _ ⟨0, Or.inl rfl⟩),
    torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hℓ⟩

/-- **Traversing a periodic seamed map `n` times multiplies its torus class by `n`.** Let
`u : ℝ × ℝ → F` be continuous with the seam relation `u (s, t + 1) = φ (u (s, t))` and periodic in
`s` with period `T`. Let `p` be the loop of seamed paths `u (T s, ·)` and `q` the loop
`u (n T s, ·)`, both at `γ`, for an integer `n`. Then the torus class of `q` is `n` times that of
`p`: the circle of seamed paths tracing `q` is the circle tracing `p` composed with the `n`-fold
cover `θ ↦ n • θ` of `ℝ / ℤ`, which multiplies the class of the parameter torus by `n`. -/
theorem torusClassHom_ofMul_mk_eq_zsmul_of_apply_add {γ : SeamedPath φ} {u : ℝ × ℝ → F}
    (hu : Continuous u) (hseam : ∀ s t, u (s, t + 1) = φ (u (s, t))) {T : ℝ}
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (n : ℤ) {p q : Ω^ (Fin 1) (SeamedPath φ) γ}
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (hq : ∀ s t : unitInterval, (q fun _ ↦ s).val t = u (n * T * s, t)) :
    torusClassHom φ γ (Additive.ofMul ⟦q⟧) = n • torusClassHom φ γ (Additive.ofMul ⟦p⟧) := by
  obtain ⟨ℓ, hℓ⟩ := exists_unitAddCircle_apply_eq_of_apply_add hu hseam hper
  let μ : C(UnitAddCircle, UnitAddCircle) := ⟨fun θ ↦ n • θ, continuous_zsmul n⟩
  have hp' : ∀ t : unitInterval, ℓ (t : ℝ) = p (fun _ ↦ t) := fun t ↦
    ext fun s ↦ (hℓ t s).trans (hp t s).symm
  have hμ (x : ℝ) : μ x = ((n * x : ℝ) : UnitAddCircle) := by
    rw [ContinuousMap.coe_mk, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  -- The circle `ℓ ∘ μ` traces `q`, since `n • [t] = [n t]` in `ℝ / ℤ`.
  have hq' : ∀ t : unitInterval, (ℓ.comp μ) (t : ℝ) = q (fun _ ↦ t) := fun t ↦ ext fun s ↦ by
    rw [ContinuousMap.comp_apply, hq, hμ, hℓ, mul_left_comm, mul_assoc]
  -- Its swept torus is the swept torus of `ℓ` after winding the loop coordinate `n` times.
  have hswept : (sectionFamily φ (ℓ.comp μ)).comp ContinuousMap.prodSwap =
      ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap).comp
        ((ContinuousMap.id UnitAddCircle).prodMap μ) := by
    ext ⟨t, s⟩
    simp
  rw [torusClassHom_ofMul_mk_eq_singularHomologyMap φ q _ hq', hswept,
    ContinuousMap.singularHomologyMap_comp,
    singularHomologyMap_prodMap_id_zsmul_addCircleProdFundamentalClass, map_zsmul]
  exact congrArg (n • ·) (torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hp').symm

/-- **The torus class of a multiply covered closed seamed loop.** Let `u : ℝ × ℝ → F` be continuous
with the seam relation `u (s, t + 1) = φ (u (s, t))`, periodic in `s` with period `T > 0`, and
depending on `s`, with minimal period `T₀` in `s` and multiplicity `m = T / T₀`. Let `p` be the loop
of seamed paths `u (T s, ·)` and `p₀` the loop `u (T₀ s, ·)` of the underlying simple loop, both at
`γ`. Then the torus class of `p` is `m` times that of `p₀`. -/
theorem torusClassHom_eq_multiplicity_smul [T1Space F] {γ : SeamedPath φ} {u : C(ℝ × ℝ, F)}
    (hseam : ∀ s t, u (s, t + 1) = φ (u (s, t))) {T : ℝ} (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (hne : ∃ s t, u (s, t) ≠ u (0, t))
    {p p₀ : Ω^ (Fin 1) (SeamedPath φ) γ}
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (hp₀ : ∀ s t : unitInterval, (p₀ fun _ ↦ s).val t =
      u ((translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u * s, t)) :
    torusClassHom φ γ (Additive.ofMul ⟦p⟧) =
      ((Flow.ClosedOrbit.mk (u.translationTrajectory hT hper hne)).multiplicity : ℤ) •
        torusClassHom φ γ (Additive.ofMul ⟦p₀⟧) := by
  refine torusClassHom_ofMul_mk_eq_zsmul_of_apply_add φ u.continuous hseam
    apply_add_minimalPeriod_translationFlow_fst _ hp₀ fun s t ↦ ?_
  rw [hp]
  congr 2
  have hm := (u.translationTrajectory hT hper hne).multiplicity_mul_minimalPeriod
  rw [ContinuousMap.point_translationTrajectory, ContinuousMap.period_translationTrajectory] at hm
  push_cast at hm ⊢
  linear_combination (-(s : ℝ)) * hm

/-- **The mapping-torus boundary of the torus class of a loop of seamed paths** is the class of its
loop of start points. For a loop `p` of `φ`-seamed paths at `γ`, parametrized by the circle as
`ℓ`, and the loop `g : s ↦ (ℓ s)(0)` of start points, with the sign `ε = torusWangSign` of the Wang
boundary of the parameter torus, `ε • ∂ (torusClassHom φ γ [p]) = g_*[S¹]`. -/
theorem torusWangSign_smul_wangδ_torusClassHom_ofMul_mk {γ : SeamedPath φ}
    (p : Ω^ (Fin 1) (SeamedPath φ) γ) (ℓ : C(UnitAddCircle, SeamedPath φ))
    (hℓ : ∀ t : unitInterval, ℓ (t : ℝ) = p (fun _ ↦ t)) (g : C(UnitAddCircle, F))
    (hg : ∀ s, (ℓ s).val 0 = g s) :
    MappingTorus.torusWangSign • (MappingTorus.wangδ φ (ModuleCat.of ℤ ℤ) 1).hom
        (torusClassHom φ γ (Additive.ofMul ⟦p⟧)) =
      ContinuousMap.singularHomologyMap ℤ 1 g (AddCircle.fundamentalClass 1) := by
  rw [torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hℓ]
  exact torusWangSign_smul_wangδ_singularHomologyMap_sectionFamily_comp_prodSwap φ ℓ g hg

/-- **The torus class of a reversed loop of seamed paths.** Reversing time turns a loop of
`φ`-seamed paths at `γ` into a loop of `φ⁻¹`-seamed paths at the reversed path `γ⁻`
(`TauCeti.SeamedPath.symmHomeomorph`). The torus that it sweeps out in `Y_{φ⁻¹}` is the image
under `Y_φ ≃ₜ Y_{φ⁻¹}` (`TauCeti.MappingTorus.symmHomeomorph`) of the torus swept out by the loop,
with the circle coordinate of the sections reversed, so its torus class is the negative of the
image of the torus class of the loop. -/
theorem torusClassHom_symm_ofMul_map_symmHomeomorph (γ : SeamedPath φ)
    (a : Additive (HomotopyGroup (Fin 1) (SeamedPath φ) γ)) :
    torusClassHom φ.symm (symmHomeomorph φ γ) (Additive.ofMul (HomotopyGroup.map
        (symmHomeomorph φ).toContinuousMap rfl a.toMul)) =
      -ContinuousMap.singularHomologyMap ℤ 2
        (MappingTorus.symmHomeomorph φ).toContinuousMap
        (torusClassHom φ γ a) := by
  induction a using Additive.rec with | ofMul a =>
  induction a using Quotient.inductionOn with | h p =>
  obtain ⟨ℓ, hℓ⟩ := GenLoop.exists_unitAddCircle_apply_eq p
  -- The reversed loop is traced by the reversed circle of seamed paths.
  have hℓ' : ∀ t : unitInterval,
      ((symmHomeomorph φ).toContinuousMap.comp ℓ) (t : ℝ) =
        GenLoop.map (symmHomeomorph φ).toContinuousMap rfl p
          (fun _ ↦ t) := fun t ↦ by
    rw [ContinuousMap.comp_apply, hℓ, GenLoop.map_apply]
  -- Its swept torus is the swept torus of `ℓ` with the first circle reversed, carried to `Y_{φ⁻¹}`.
  have hswept : (sectionFamily φ.symm
      ((symmHomeomorph φ).toContinuousMap.comp ℓ)).comp
        ContinuousMap.prodSwap =
      ((MappingTorus.symmHomeomorph φ).toContinuousMap.comp
        ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap)).comp
          ((Homeomorph.neg UnitAddCircle).toContinuousMap.prodMap
            (ContinuousMap.id UnitAddCircle)) := by
    rw [sectionFamily_symmHomeomorph_comp]
    ext ⟨t, s⟩
    simp
  have hmap := torusClassHom_ofMul_mk_eq_singularHomologyMap φ.symm _ _ hℓ'
  rw [hswept, ContinuousMap.singularHomologyMap_comp,
    singularHomologyMap_prodMap_neg_addCircleProdFundamentalClass, map_neg,
    ContinuousMap.singularHomologyMap_comp,
    ← torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hℓ] at hmap
  -- The class of the image loop is the image of the class (`HomotopyGroup.map_mk`).
  exact hmap

/-- **The reflected loop, read loop coordinate first, sweeps the torus class.** Let `p` be a loop
of `φ`-seamed paths at `γ`, parametrized by the circle as `ℓ`, and `s ↦ ℓ (-s)` the reflected
circle. Its family of sections `(s, t) ↦ mk φ (ℓ (-s) t) t`, on the parameter torus in the order
`(s, t)`, carries the class of the parameter torus to the torus class of `p`, which reads the
unreflected loop in the order `(t, s)`. The two parametrizations differ by the quarter turn
`(s, t) ↦ (t, -s)`, which preserves the class. -/
theorem singularHomologyMap_sectionFamily_comp_neg_eq_torusClassHom
    {γ : SeamedPath φ} (p : Ω^ (Fin 1) (SeamedPath φ) γ) (ℓ : C(UnitAddCircle, SeamedPath φ))
    (hℓ : ∀ t : unitInterval, ℓ (t : ℝ) = p (fun _ ↦ t)) :
    ContinuousMap.singularHomologyMap ℤ 2
        (sectionFamily φ (ℓ.comp (Homeomorph.neg UnitAddCircle).toContinuousMap))
        (addCircleProdFundamentalClass 1 1) =
      torusClassHom φ γ (Additive.ofMul ⟦p⟧) := by
  have hmap : sectionFamily φ
      (ℓ.comp (Homeomorph.neg UnitAddCircle).toContinuousMap) =
      ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap).comp
        ((ContinuousMap.prodSwap : C(UnitAddCircle × UnitAddCircle, _)).comp
          ((Homeomorph.neg UnitAddCircle).toContinuousMap.prodMap
            (ContinuousMap.id UnitAddCircle))) := by
    ext ⟨s, t⟩
    simp
  rw [hmap, ContinuousMap.singularHomologyMap_comp,
    singularHomologyMap_prodSwap_comp_prodMap_neg_addCircleProdFundamentalClass,
    torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hℓ]

/-- **The reflected loop, read circle coordinate first, sweeps the opposite class.** For a loop `p`
of `φ`-seamed paths at `γ`, parametrized by the circle as `ℓ`, the family of sections of the
reflected circle `s ↦ ℓ (-s)`, read in the order `(t, s)` as `(t, s) ↦ mk φ (ℓ (-s) t) t`, carries
the class of the parameter torus to minus the torus class of `p`: it differs from the torus swept
by `p` in this order by the reflection `(t, s) ↦ (t, -s)`. -/
theorem singularHomologyMap_sectionFamily_comp_neg_comp_prodSwap_eq_neg_torusClassHom
    {γ : SeamedPath φ} (p : Ω^ (Fin 1) (SeamedPath φ) γ) (ℓ : C(UnitAddCircle, SeamedPath φ))
    (hℓ : ∀ t : unitInterval, ℓ (t : ℝ) = p (fun _ ↦ t)) :
    ContinuousMap.singularHomologyMap ℤ 2
        ((sectionFamily φ
          (ℓ.comp (Homeomorph.neg UnitAddCircle).toContinuousMap)).comp
            ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1) =
      -torusClassHom φ γ (Additive.ofMul ⟦p⟧) := by
  have hmap : (sectionFamily φ
      (ℓ.comp (Homeomorph.neg UnitAddCircle).toContinuousMap)).comp
        ContinuousMap.prodSwap =
      ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap).comp
        ((ContinuousMap.id UnitAddCircle).prodMap
          (Homeomorph.neg UnitAddCircle).toContinuousMap) := by
    ext ⟨t, s⟩
    simp
  rw [hmap, ContinuousMap.singularHomologyMap_comp,
    singularHomologyMap_prodMap_id_neg_addCircleProdFundamentalClass, map_neg,
    torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hℓ]
  -- the two negations are taken in the same homology group, presented through the singular
  -- chains `singularChains ℤ` on the left and the singular homology functor on the right
  rfl

end TauCeti.SeamedPath
