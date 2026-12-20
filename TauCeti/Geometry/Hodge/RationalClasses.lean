/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.Decomposition
public import TauCeti.Geometry.Hodge.Morphism
public import TauCeti.Geometry.Hodge.Tate.Basic

/-!
# Rational classes of a given Hodge type

Let `hs` be a pure Hodge structure of weight `n` on a complex vector space `W` with conjugation
`ω`, and let `i : V → W` be a `ℚ`-linear comparison map from a rational vector space `V`. The
rational classes of type `(p, n - p)` are the vectors of `V` that `i` sends into the Hodge
component `H^{p,n-p}`. The definition does not require that `i` is injective or that its image is
fixed by `ω`.

If the image of `i` is fixed by `ω`, then in weight `2 * p` a vector is a rational class of type
`(p, p)` exactly when its image lies in `F^p`. In every other weight the rational classes are the
kernel of `i`, so they are zero when `i` is injective. For a smooth projective complex variety `X`
and the comparison `H^{2p}(X, ℚ) → H^{2p}(X, ℂ)`, the rational classes of type `(p, p)` are the
rational Hodge classes `Hdg^{2p}(X, ℚ)`.

## Main declarations

* `TauCeti.Hodge.HodgeStructureOn.rationalClasses`: the rational classes of type `(p, n - p)`.
* `TauCeti.Hodge.HodgeStructureOn.mem_rationalClasses_iff_mem_F`: in weight `2 * p`, with image
  fixed by the conjugation, membership is membership of the image in `F^p`.
* `TauCeti.Hodge.HodgeStructureOn.rationalClasses_eq_ker`: off weight `2 * p`, with image fixed by
  the conjugation, the rational classes are the kernel of the comparison map.
* `TauCeti.Hodge.HodgeStructureOn.rationalClasses_le_comap`: a morphism of Hodge structures that
  commutes with the comparison maps sends rational classes to rational classes.
* `TauCeti.Hodge.HodgeStructureOn.comap_rationalClasses`: transport along a linear equivalence
  that intertwines the conjugations.
* `TauCeti.Hodge.tate_rationalClasses`: the rational classes of `ℤ(m)` for the inclusion
  `ℚ → ℂ`.

## References

* P. Deligne, *The Hodge conjecture*, §§1–2.
-/

public section

namespace TauCeti.Hodge

namespace HodgeStructureOn

variable {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [Module ℚ W] [IsScalarTower ℚ ℂ W]
variable [AddCommGroup W'] [Module ℂ W'] [Module ℚ W'] [IsScalarTower ℚ ℂ W']
variable {ω : Conjugation W} {ω' : Conjugation W'} {n : ℤ}

/-- The rational classes of type `(p, n - p)` for a `ℚ`-linear comparison map `i : V → W`: the
inverse image under `i` of the Hodge component `H^{p,n-p}`. -/
noncomputable def rationalClasses (hs : HodgeStructureOn W ω n) (i : V →ₗ[ℚ] W) (p : ℤ) :
    Submodule ℚ V :=
  ((hs.piece p).restrictScalars ℚ).comap i

theorem rationalClasses_def (hs : HodgeStructureOn W ω n) (i : V →ₗ[ℚ] W) (p : ℤ) :
    hs.rationalClasses i p = ((hs.piece p).restrictScalars ℚ).comap i :=
  (rfl)

/-- A vector is a rational class of type `(p, n - p)` exactly when its image lies in the Hodge
component `H^{p,n-p}`. -/
@[simp]
theorem mem_rationalClasses_iff (hs : HodgeStructureOn W ω n) (i : V →ₗ[ℚ] W) (p : ℤ) {v : V} :
    v ∈ hs.rationalClasses i p ↔ i v ∈ hs.piece p :=
  Iff.rfl

/-- The kernel of the comparison map consists of rational classes of every type. -/
theorem ker_le_rationalClasses (hs : HodgeStructureOn W ω n) (i : V →ₗ[ℚ] W) (p : ℤ) :
    LinearMap.ker i ≤ hs.rationalClasses i p := fun v hv ↦ by
  rw [LinearMap.mem_ker] at hv
  rw [mem_rationalClasses_iff, hv]
  exact zero_mem _

/-- For the zero comparison map, every vector is a rational class of every type. -/
@[simp]
theorem rationalClasses_zero (hs : HodgeStructureOn W ω n) (p : ℤ) :
    hs.rationalClasses (0 : V →ₗ[ℚ] W) p = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ hs.ker_le_rationalClasses 0 p (by simp)

/-- Precomposing the comparison map with a linear map takes the rational classes to their
inverse image. -/
theorem rationalClasses_comp (hs : HodgeStructureOn W ω n) (i : V →ₗ[ℚ] W) (f : V' →ₗ[ℚ] V)
    (p : ℤ) : hs.rationalClasses (i ∘ₗ f) p = (hs.rationalClasses i p).comap f :=
  (rfl)

/-- In weight `2 * p`, if the comparison map has image fixed by the conjugation, a vector is a
rational class of type `(p, p)` exactly when its image lies in `F^p`. -/
theorem mem_rationalClasses_iff_mem_F (hs : HodgeStructureOn W ω n) {i : V →ₗ[ℚ] W}
    (hi : ∀ v, ω.toEquiv (i v) = i v) {p : ℤ} (hn : n = 2 * p) {v : V} :
    v ∈ hs.rationalClasses i p ↔ i v ∈ hs.F p := by
  rw [mem_rationalClasses_iff, hs.mem_piece_iff_of_conj_eq p (hi v),
    show n - p = p by omega, and_self]

/-- Off weight `2 * p`, if the comparison map has image fixed by the conjugation, the rational
classes of type `(p, n - p)` are the kernel of the comparison map: a fixed vector of `H^{p,n-p}`
also lies in `H^{n-p,p}`, and these two components meet only in zero. -/
theorem rationalClasses_eq_ker (hs : HodgeStructureOn W ω n) {i : V →ₗ[ℚ] W}
    (hi : ∀ v, ω.toEquiv (i v) = i v) {p : ℤ} (hn : n ≠ 2 * p) :
    hs.rationalClasses i p = LinearMap.ker i := by
  refine le_antisymm (fun v hv ↦ ?_) (hs.ker_le_rationalClasses i p)
  rw [mem_rationalClasses_iff] at hv
  have hv' := hs.conj_mem_piece hv
  rw [hi v] at hv'
  have hdisj : Disjoint (hs.piece p) (hs.piece (n - p)) :=
    hs.piece_iSupIndep.pairwiseDisjoint (show p ≠ n - p by omega)
  exact LinearMap.mem_ker.mpr (Submodule.disjoint_def.mp hdisj _ hv hv')

/-- Off weight `2 * p`, if the comparison map is injective with image fixed by the conjugation,
there are no nonzero rational classes of type `(p, n - p)`. -/
theorem rationalClasses_eq_bot (hs : HodgeStructureOn W ω n) {i : V →ₗ[ℚ] W}
    (hi : ∀ v, ω.toEquiv (i v) = i v) (hinj : Function.Injective i) {p : ℤ} (hn : n ≠ 2 * p) :
    hs.rationalClasses i p = ⊥ := by
  rw [hs.rationalClasses_eq_ker hi hn, LinearMap.ker_eq_bot.mpr hinj]

/-- A morphism of Hodge structures `g` and a linear map `f` that commute with the comparison maps
send rational classes of type `(p, n - p)` to rational classes of the same type. -/
theorem rationalClasses_le_comap {hs : HodgeStructureOn W ω n} {hs' : HodgeStructureOn W' ω' n}
    {g : W →ₗ[ℂ] W'} (hg : hs.IsMorphism hs' g) {i : V →ₗ[ℚ] W} {i' : V' →ₗ[ℚ] W'}
    {f : V →ₗ[ℚ] V'} (hcomm : ∀ v, g (i v) = i' (f v)) (p : ℤ) :
    hs.rationalClasses i p ≤ (hs'.rationalClasses i' p).comap f := fun v hv ↦ by
  rw [Submodule.mem_comap, mem_rationalClasses_iff, ← hcomm]
  exact hg.map_piece_le p (Submodule.mem_map_of_mem ((hs.mem_rationalClasses_iff i p).mp hv))

/-- The image form of `TauCeti.Hodge.HodgeStructureOn.rationalClasses_le_comap`. -/
theorem map_rationalClasses_le {hs : HodgeStructureOn W ω n} {hs' : HodgeStructureOn W' ω' n}
    {g : W →ₗ[ℂ] W'} (hg : hs.IsMorphism hs' g) {i : V →ₗ[ℚ] W} {i' : V' →ₗ[ℚ] W'}
    {f : V →ₗ[ℚ] V'} (hcomm : ∀ v, g (i v) = i' (f v)) (p : ℤ) :
    (hs.rationalClasses i p).map f ≤ hs'.rationalClasses i' p :=
  Submodule.map_le_iff_le_comap.mpr (rationalClasses_le_comap hg hcomm p)

/-- Transporting a Hodge structure along a linear equivalence that intertwines the conjugations
does not change its rational classes, once the comparison map is composed with the
equivalence. -/
@[simp]
theorem comap_rationalClasses (e : W ≃ₗ[ℂ] W') (he : ∀ x, e (ω.toEquiv x) = ω'.toEquiv (e x))
    (hs : HodgeStructureOn W' ω' n) (i : V →ₗ[ℚ] W) (p : ℤ) :
    (hs.comap e he).rationalClasses i p =
      hs.rationalClasses ((e.toLinearMap.restrictScalars ℚ) ∘ₗ i) p := by
  ext v
  simp only [mem_rationalClasses_iff, comap_piece, Submodule.mem_comap, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap]

end HodgeStructureOn

/-- The rational classes of the Tate structure `ℤ(m)` for the inclusion `ℚ → ℂ`: all of `ℚ` in
type `(-m, -m)`, and zero in every other type. For `m = 0` this is type `(0, 0)` in weight zero,
and for `m = -1` it is type `(1, 1)` in weight two. -/
theorem tate_rationalClasses (m p : ℤ) :
    (tate m).rationalClasses (Algebra.linearMap ℚ ℂ) p = if p = -m then ⊤ else ⊥ := by
  split_ifs with hp <;> ext x <;> simp [hp]

end TauCeti.Hodge
