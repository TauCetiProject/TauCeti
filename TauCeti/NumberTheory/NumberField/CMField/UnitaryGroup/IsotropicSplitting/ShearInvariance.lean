/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.UnipotentInvariance

/-!
# Shear invariance, and the stabiliser of a frame

Let `V` be a hermitian space over a CM field `E` with an adelic frame. This file defines the shears
along a column `u` over `E` at a set `U` of finite places, as a condition on functions on the adelic
unitary group: `F` is shear invariant at `g` if `F(ν g) = F(g)` for every shear `ν`. If `u` is the
frame of a rational isotropic splitting, the adelic unipotent elements of the splitting supported on
`U` are shears. For nonempty `U` and `F` continuous and left invariant under the rational points,
strong approximation then gives invariance at `g` under the whole adelic unipotent radical.

It also defines the group of the adelic points fixing `e k`, for an adele `e` and the frame `k` of a
splitting. For an idempotent `e` these are the points fixing `k` at the places where `e` is `1`.

## Main definitions

* `TauCeti.FramedHermitianSpace.ShearInvariant`: invariance of a function at a point under the
  shears along a column at a set of finite places.
* `TauCeti.IsotropicSplitting.frameStabilizer`: the stabiliser of `e k`.

## Main results

* `TauCeti.FramedHermitianSpace.ShearInvariant.apply_adelicUnipotent_mul`: a function that is shear
  invariant at `g` has the same value at `g` and `n g`, for every unipotent element `n` supported on
  `U`.
* `TauCeti.FramedHermitianSpace.ShearInvariant.apply_adelicUnipotent_mul_eq`: the same for every
  adelic unipotent element `n`, if the function is continuous and left invariant under the rational
  points.
* `TauCeti.IsotropicSplitting.adelicUnipotent_mem_frameStabilizer`: the adelic unipotent elements of
  a splitting fix `e k`.

## Attribution

The definitions are `New.Space.Splitting.ShearInvariant`, stated there for partial means, and
`New.Space.Splitting.frameStabilizer`, in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends from
grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ n₁ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype n₁] [DecidableEq n₁] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀} {V₁ : FramedHermitianSpace E s₁}

/-! ### Shear invariance -/

namespace FramedHermitianSpace

variable (V) in
/-- **Shear invariance.** Let `u` be a column over `E` and `U` a set of finite places with indicator
`e_U`. A function `F` on `G(V)` is *shear invariant* along `u` for `U` at `g` if `F(ν g) = F(g)` for
every `ν ∈ G(V)` that is `1` at the infinite places and whose finite component has matrix
`1 + (e_U)* x⁻¹ u c - e_U a`, for a row `c` with `c x⁻¹ u = 0` and a matrix `a`; here `x⁻¹ u` is `u`
read in the finite adelic frame `x` of `V`. If `U` is disjoint from its conjugate, such a `ν` is
`1 + x⁻¹ u c` at the conjugates of the places of `U`, and `1` at the places outside `U` and its
conjugate. -/
def ShearInvariant (u : Matrix n Unit E) (U : Set (HeightOneSpectrum (𝓞 E))) {X : Type*}
    (F : adelicUnitaryGroup E s → X) (g : adelicUnitaryGroup E s) : Prop :=
  ∀ (ν : adelicUnitaryGroup E s) (c : Matrix Unit n 𝔸ᶠ[E]) (a : Matrix n n 𝔸ᶠ[E]),
    (c * ((V.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _)) : Matrix Unit Unit 𝔸ᶠ[E]) = 0 →
    (ν : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 = 1 →
    ((ν : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E]) =
      1 + (star (FiniteAdeleRing.indicatorOne (K := E) U) •
          ((V.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) * c) -
        FiniteAdeleRing.indicatorOne (K := E) U • a) →
    F (ν * g) = F g

/-- The definition of shear invariance. -/
theorem shearInvariant_iff {u : Matrix n Unit E} {U : Set (HeightOneSpectrum (𝓞 E))} {X : Type*}
    {F : adelicUnitaryGroup E s → X} {g : adelicUnitaryGroup E s} :
    V.ShearInvariant u U F g ↔
      ∀ (ν : adelicUnitaryGroup E s) (c : Matrix Unit n 𝔸ᶠ[E]) (a : Matrix n n 𝔸ᶠ[E]),
        (c * ((V.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _)) :
          Matrix Unit Unit 𝔸ᶠ[E]) = 0 →
        (ν : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 = 1 →
        ((ν : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E]) =
          1 + (star (FiniteAdeleRing.indicatorOne (K := E) U) •
              ((V.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) * c) -
            FiniteAdeleRing.indicatorOne (K := E) U • a) →
        F (ν * g) = F g :=
  Iff.rfl

variable {j : Eˣ} (hj : star (j : E) = -j)

/-- **Unipotent elements supported on `U` are shears.** Let `A` be a splitting with frame the
column `u`. If `F` is shear invariant along `u` for `U` at `g`, then `F(n(c, b) g) = F(g)` for the
unipotent elements `n(c, b)` of `A` whose parameters vanish at the infinite places and are multiples
of the indicator `e_U` at the finite places. -/
theorem ShearInvariant.apply_adelicUnipotent_mul {A : IsotropicSplitting V.gram V₁.gram Unit}
    {U : Set (HeightOneSpectrum (𝓞 E))} {X : Type*} {F : adelicUnitaryGroup E s → X}
    {g : adelicUnitaryGroup E s} (h : V.ShearInvariant A.k U F g)
    (c : Matrix n₁ Unit 𝔸ᶠ[E]) (b : Matrix Unit Unit 𝔸ᶠ[E]) :
    F (A.adelicUnipotent hj (0, FiniteAdeleRing.indicatorOne (K := E) U • c)
      (0, FiniteAdeleRing.indicatorOne (K := E) U • b) * g) = F g := by
  set e := FiniteAdeleRing.indicatorOne (K := E) U
  set S := A.finiteSplitting
  set i : 𝔸ᶠ[E]ˣ := Units.map (algebraMap E 𝔸ᶠ[E] : E →* 𝔸ᶠ[E]) j
  refine h _ (cᴴ * S.ιCoord - (⅟(2 : 𝔸ᶠ[E]) • ((↑i⁻¹ : 𝔸ᶠ[E]) • bᴴ + e • (cᴴ * c))) * S.lCoord)
    (S.ι * c * S.lCoord + S.k * (⅟(2 : 𝔸ᶠ[E]) • (↑i⁻¹ : 𝔸ᶠ[E]) • b) * S.lCoord) ?_ ?_ ?_
  · rw [← A.finiteSplitting_k]
    simp [S, Matrix.sub_mul, Matrix.mul_assoc, -IsotropicSplitting.finiteSplitting_k]
  · simp [IsotropicSplitting.unipotent_zero_zero]
  · rw [← A.finiteSplitting_k, IsotropicSplitting.adelicUnipotent_snd,
      IsotropicSplitting.val_unipotent]
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sub,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, smul_add, smul_sub, smul_smul]
    module

/-- **Shear invariance gives invariance under a radical.** Let `A` be a splitting with frame the
column `u`, and let `F` be continuous and left invariant under the rational points. If `F` is shear
invariant along `u` at `g` for a nonempty set of finite places, then `F(n g) = F(g)` for every
adelic unipotent element `n` of `A`. -/
theorem ShearInvariant.apply_adelicUnipotent_mul_eq {A : IsotropicSplitting V.gram V₁.gram Unit}
    {U : Set (HeightOneSpectrum (𝓞 E))} (hU : U.Nonempty) {X : Type*} [TopologicalSpace X]
    [T2Space X] {F : adelicUnitaryGroup E s → X} (hF : Continuous F)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g) {g : adelicUnitaryGroup E s}
    (h : V.ShearInvariant A.k U F g)
    (c : Matrix n₁ Unit (InfiniteAdeleRing E) × Matrix n₁ Unit 𝔸ᶠ[E])
    (b : Matrix Unit Unit (InfiniteAdeleRing E) × Matrix Unit Unit 𝔸ᶠ[E]) :
    F (A.adelicUnipotent hj c b * g) = F g :=
  A.apply_adelicUnipotent_mul_eq_of_forall_indicatorOne_smul hj hU hF
    (fun ξ β ↦ hΓ _ (A.adelicUnipotent_mem_rationalPoints hj ξ β))
    (h.apply_adelicUnipotent_mul hj) c b

end FramedHermitianSpace

namespace IsotropicSplitting

/-! ### The stabiliser of a multiple of the frame -/

/-- For an adele `e`, the group of the `g ∈ G(V)` with `g (e k) = e k`, for the adelic frame `k` of
`D`. If `e` is idempotent, it consists of the `g` fixing `k` at the places where `e` is `1`. -/
def frameStabilizer (D : IsotropicSplitting V.gram V₀.gram p) (e : 𝔸[E]) :
    Subgroup (adelicUnitaryGroup E s) :=
  ((MulAction.stabilizer (GL n (InfiniteAdeleRing E)) (e.1 • D.infiniteSplitting.k)).prod
    (MulAction.stabilizer (GL n 𝔸ᶠ[E]) (e.2 • D.finiteSplitting.k))).subgroupOf _

variable (D : IsotropicSplitting V.gram V₀.gram p)

/-- `g` lies in the stabiliser of `e k` when `g (e k) = e k` at the infinite and at the finite
places. -/
theorem mem_frameStabilizer_iff {e : 𝔸[E]} {g : adelicUnitaryGroup E s} :
    g ∈ D.frameStabilizer e ↔
      ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E)) *
          (e.1 • D.infiniteSplitting.k) = e.1 • D.infiniteSplitting.k ∧
        ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E]) *
          (e.2 • D.finiteSplitting.k) = e.2 • D.finiteSplitting.k := by
  simp only [frameStabilizer, Subgroup.mem_subgroupOf, Subgroup.mem_prod,
    MulAction.mem_stabilizer_iff, GeneralLinearGroup.smul_def]

/-- An element fixing the adelic frame `k` fixes `e k` for every adele `e`. -/
theorem mem_frameStabilizer_of_mul_k {g : adelicUnitaryGroup E s}
    (h₁ : ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E)) *
      D.infiniteSplitting.k = D.infiniteSplitting.k)
    (h₂ : ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k) (e : 𝔸[E]) : g ∈ D.frameStabilizer e := by
  rw [mem_frameStabilizer_iff, Matrix.mul_smul, Matrix.mul_smul, h₁, h₂]
  exact ⟨rfl, rfl⟩

/-- The adelic unipotent elements of `D` fix its frame. -/
theorem adelicUnipotent_mem_frameStabilizer {j : Eˣ} (hj : star (j : E) = -j) (e : 𝔸[E])
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicUnipotent hj c b ∈ D.frameStabilizer e :=
  D.mem_frameStabilizer_of_mul_k (by rw [adelicUnipotent_fst, unipotent_mul_k])
    (by rw [adelicUnipotent_snd, unipotent_mul_k]) e

end IsotropicSplitting

end TauCeti
