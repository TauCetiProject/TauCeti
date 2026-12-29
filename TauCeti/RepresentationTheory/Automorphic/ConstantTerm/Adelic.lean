/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Discrete
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Height
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Constant terms along closed subgroups of an adelic group

Let `G` be an affine group of finite type over a number field `K`, let `P` be a closed subgroup of
`G`, for instance a parabolic subgroup, and let `N` be its unipotent radical. The *constant term*
along `P` of a left `G(K)`-invariant function `f` on `G(𝔸_K)` is

  `f_P(g) = ∫_{N(K) \ N(𝔸_K)} f(n g) dn`

for the invariant measure of total mass one. This is `Subgroup.constantTerm` for the diagonal
`Γ = G(K)` and the adelic points of `N`.

The growth estimate uses that `N(K) \ N(𝔸_K)` is compact. This always holds for unipotent `N`; it is
a hypothesis here, stated as an instance argument. The invariance properties do not need it.

## Main declarations

* `TauCeti.AdelicPoints.unipotentRadicalPoints`: the adelic points of the unipotent radical of `P`.
* `TauCeti.AdelicPoints.constantTerm`: the constant term along `P`.
* `TauCeti.AdelicPoints.constantTerm_conjugate`: `f_{γPγ⁻¹}(γ g) = f_P(g)` for `γ ∈ G(K)`.
* `TauCeti.AdelicPoints.constantTerm_diagonal_mul`: `f_P` is left invariant under `P(K)`.
* `TauCeti.AdelicPoints.constantTerm_unipotentRadical_mul`: `f_P` is left invariant under `N(𝔸_K)`.
* `TauCeti.HasModerateGrowth.adelicConstantTerm`: `f_P` has moderate growth if `f` does.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), Definition 6.13.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat
open scoped Pointwise

universe u

namespace TauCeti

namespace AdelicPoints

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The adelic points `N(𝔸_K)` of the unipotent radical `N` of a closed subgroup `P` of `G`. -/
abbrev unipotentRadicalPoints (P : HopfIdeal K G) : Subgroup (AdelicPoints (𝓞 K) K G) :=
  quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K (AdeleRing (𝓞 K) K))

/-- The adelic points of the unipotent radical are closed in `G(𝔸_K)`. -/
theorem isClosed_unipotentRadicalPoints (P : HopfIdeal K G) :
    IsClosed (unipotentRadicalPoints P : Set (AdelicPoints (𝓞 K) K G)) :=
  PointTopology.isClosed_quotientPointsSubgroup _ G.obj P.unipotentRadical

instance (P : HopfIdeal K G) : LocallyCompactSpace (unipotentRadicalPoints P) :=
  (isClosed_unipotentRadicalPoints P).isClosedEmbedding_subtypeVal.locallyCompactSpace

instance (P : HopfIdeal K G) : SecondCountableTopology (unipotentRadicalPoints P) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- For a rational point `γ`, the adelic points of the unipotent radical of `γ P γ⁻¹` are the
conjugate by `γ` of those of the unipotent radical of `P`. -/
theorem map_conj_unipotentRadicalPoints (P : HopfIdeal K G) (γ : WithConv (G →ₐ[K] K)) :
    (unipotentRadicalPoints P).map (MulAut.conj (diagonal (𝓞 K) K G γ)) =
      unipotentRadicalPoints (P.conjugate γ) := by
  rw [unipotentRadicalPoints, unipotentRadicalPoints, HopfIdeal.unipotentRadical_conjugate,
    quotientPointsSubgroup_conjugate, diagonal_eq_mapValue]
  -- the pointwise action of an automorphism on subgroups is by definition the image under it
  rfl

/-- The **constant term** `f_P(g) = ∫ f(n g) dn` along a closed subgroup `P` of `G`, over
`N(K) \ N(𝔸_K)` for the unipotent radical `N` of `P`. -/
def constantTerm (P : HopfIdeal K G) (f : AdelicPoints (𝓞 K) K G → V) :
    AdelicPoints (𝓞 K) K G → V :=
  (diagonal (𝓞 K) K G).range.constantTerm (unipotentRadicalPoints P) f

/-- The constant term along `P` as a constant term for the rational diagonal. -/
theorem constantTerm_def (P : HopfIdeal K G) (f : AdelicPoints (𝓞 K) K G → V) :
    constantTerm P f = (diagonal (𝓞 K) K G).range.constantTerm (unipotentRadicalPoints P) f :=
  (rfl)

variable {f : AdelicPoints (𝓞 K) K G → V}

/-- Constant terms along conjugate subgroups: `f_{γPγ⁻¹}(γ g) = f_P(g)` for `γ ∈ G(K)`. -/
theorem constantTerm_conjugate (P : HopfIdeal K G) (hf : Continuous f)
    (hinv : ∀ γ x, f (diagonal (𝓞 K) K G γ * x) = f x) (γ : WithConv (G →ₐ[K] K))
    (g : AdelicPoints (𝓞 K) K G) :
    constantTerm (P.conjugate γ) f (diagonal (𝓞 K) K G γ * g) = constantTerm P f g :=
  Subgroup.constantTerm_mul_left_of_map_conj_eq _ _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
    (map_conj_unipotentRadicalPoints P γ) hf (by rintro _ ⟨γ, rfl⟩ x; exact hinv γ x) g

/-- The constant term along `P` is left invariant under `P(K)`. -/
theorem constantTerm_diagonal_mul (P : HopfIdeal K G) (hf : Continuous f)
    (hinv : ∀ γ x, f (diagonal (𝓞 K) K G γ * x) = f x) {p : WithConv (G →ₐ[K] K)}
    (hp : p ∈ quotientPointsSubgroup G.obj P (CommAlgCat.of K K)) (g : AdelicPoints (𝓞 K) K G) :
    constantTerm P f (diagonal (𝓞 K) K G p * g) = constantTerm P f g := by
  simpa only [HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup P hp] using
    constantTerm_conjugate P hf hinv p g

/-- The constant term along `P` is left invariant under the adelic points of the unipotent
radical. -/
theorem constantTerm_unipotentRadical_mul (P : HopfIdeal K G) (hf : Continuous f)
    (hinv : ∀ γ x, f (diagonal (𝓞 K) K G γ * x) = f x) {n : AdelicPoints (𝓞 K) K G}
    (hn : n ∈ unipotentRadicalPoints P) (g : AdelicPoints (𝓞 K) K G) :
    constantTerm P f (n * g) = constantTerm P f g :=
  Subgroup.constantTerm_mul_left _ _ hn hf (by rintro _ ⟨γ, rfl⟩ x; exact hinv γ x) g

/-- The constant term along `P` has moderate growth for the height of a representation of `G` if `f`
does. -/
theorem _root_.TauCeti.HasModerateGrowth.adelicConstantTerm (P : HopfIdeal K G)
    [CompactSpace (unipotentRadicalPoints P ⧸
      (diagonal (𝓞 K) K G).range.subgroupOf (unipotentRadicalPoints P))] {n : ℕ}
    (φ : GeneralLinear.coordinateHopfAlgebra K n →ₐc[K] G) (hg : HasModerateGrowth (height φ) f)
    (hf : Continuous f) (hinv : ∀ γ x, f (diagonal (𝓞 K) K G γ * x) = f x) :
    HasModerateGrowth (height φ) (constantTerm P f) :=
  hg.constantTerm (fun x ↦ (height_pos φ x).le)
    (fun _ hC ↦ (exists_forall_mem_height_mul_le φ hC).imp fun _ hc k hk x ↦ (hc.2 k hk x).1.1)
    hf (by rintro _ ⟨γ, rfl⟩ x; exact hinv γ x)

end AdelicPoints

end TauCeti
