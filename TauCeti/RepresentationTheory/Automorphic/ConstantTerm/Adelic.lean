/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.UnipotentRadical
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic

/-!
# Constant terms along closed subgroups of an adelic group

Let `G` be an affine group of finite type over a number field `K`, let `P` be a closed subgroup of
`G`, for instance a parabolic subgroup, and let `N` be its unipotent radical. The *constant term*
along `P` of a left `G(K)`-invariant function `f` on `G(𝔸_K)` is

  `f_P(g) = ∫_{N(K) \ N(𝔸_K)} f(n g) dn`

for the invariant measure of total mass one. This is `Subgroup.constantTerm` for the diagonal
`Γ = G(K)` and the adelic points of `N`.

The definition has this meaning only when `N(K) \ N(𝔸_K)` has finite volume: for infinite volume the
average in `Subgroup.constantTerm` is zero by convention. The quotient is in fact compact, because
`N` is unipotent and `K` is a number field, but this is not proved here. The invariance properties
below hold in either case, so they do not show that the constant term is nonzero.

## Main declarations

* `TauCeti.AdelicPoints.constantTerm`: the constant term along `P`.
* `TauCeti.AdelicPoints.constantTerm_conjugate`: `f_{γPγ⁻¹}(γ g) = f_P(g)` for `γ ∈ G(K)`.
* `TauCeti.AdelicPoints.constantTerm_diagonal_mul`: `f_P` is left invariant under `P(K)`.
* `TauCeti.AdelicPoints.constantTerm_mul_left_of_mem_unipotentRadicalPoints`: `f_P` is left
  invariant under `N(𝔸_K)`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), Definition 6.13.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat
open scoped MeasureTheory

universe u

namespace TauCeti

namespace AdelicPoints

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **constant term** `f_P(g) = ∫ f(n g) dn` along a closed subgroup `P` of `G`, over
`N(K) \ N(𝔸_K)` for the unipotent radical `N` of `P`. It has this meaning when that quotient has
finite volume, in particular when it is compact, and `f` is continuous and left invariant under
`G(K)`. If the quotient had infinite volume, it would be zero. -/
def constantTerm (P : HopfIdeal K G) (f : AdelicPoints (𝓞 K) K G → V) :
    AdelicPoints (𝓞 K) K G → V :=
  (diagonal (𝓞 K) K G).range.constantTerm (unipotentRadicalPoints P) f

/-- The constant term along `P` as a constant term for the rational diagonal. -/
theorem constantTerm_def (P : HopfIdeal K G) (f : AdelicPoints (𝓞 K) K G → V) :
    constantTerm P f = (diagonal (𝓞 K) K G).range.constantTerm (unipotentRadicalPoints P) f :=
  (rfl)

variable {f : AdelicPoints (𝓞 K) K G → V}

/-- Constant terms along conjugate subgroups: `f_{γPγ⁻¹}(γ g) = f_P(g)` for `γ ∈ G(K)`. Of the
invariance of `f` under `G(K)` this uses `γ` and the rational points of the unipotent radical of
`γ P γ⁻¹`. -/
theorem constantTerm_conjugate (P : HopfIdeal K G)
    (hf : Measurable[borel (AdelicPoints (𝓞 K) K G), borel V] f)
    (γ : WithConv (G →ₐ[K] K)) (hγf : ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x)
    (hinv : ∀ δ ∈ quotientPointsSubgroup G.obj (P.conjugate γ).unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G δ * x) = f x)
    (g : AdelicPoints (𝓞 K) K G) :
    constantTerm (P.conjugate γ) f (diagonal (𝓞 K) K G γ * g) = constantTerm P f g :=
  Subgroup.constantTerm_mul_left_of_map_conj_eq _ _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
    (map_conj_unipotentRadicalPoints P γ) hf hγf
    (by
      rintro _ ⟨⟨δ, rfl⟩, hδ⟩ x
      exact hinv δ ((diagonal_mem_unipotentRadicalPoints_iff _ δ).mp hδ) x) g

/-- The constant term along `P` is left invariant under each `p ∈ P(K)` under which `f` is, if `f`
is left invariant under `N(K)`. In particular it is left invariant under `P(K)` if `f` is. -/
theorem constantTerm_diagonal_mul (P : HopfIdeal K G)
    (hf : Measurable[borel (AdelicPoints (𝓞 K) K G), borel V] f)
    {p : WithConv (G →ₐ[K] K)} (hp : p ∈ quotientPointsSubgroup G.obj P (CommAlgCat.of K K))
    (hpf : ∀ x, f (diagonal (𝓞 K) K G p * x) = f x)
    (hinv : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x)
    (g : AdelicPoints (𝓞 K) K G) :
    constantTerm P f (diagonal (𝓞 K) K G p * g) = constantTerm P f g := by
  have hP := HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup P hp
  simpa only [hP] using constantTerm_conjugate P hf p hpf (by simpa only [hP] using hinv) g

/-- The constant term along `P` is left invariant under the adelic points `N(𝔸_K)` of the unipotent
radical of `P`. This only uses that `f` is left invariant under `N(K)`. -/
theorem constantTerm_mul_left_of_mem_unipotentRadicalPoints (P : HopfIdeal K G)
    (hf : Measurable[borel (AdelicPoints (𝓞 K) K G), borel V] f)
    (hinv : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x)
    {n : AdelicPoints (𝓞 K) K G} (hn : n ∈ unipotentRadicalPoints P) (g : AdelicPoints (𝓞 K) K G) :
    constantTerm P f (n * g) = constantTerm P f g :=
  Subgroup.constantTerm_mul_left _ _ hn hf (by
    rintro _ ⟨⟨γ, rfl⟩, hγ⟩ x
    exact hinv γ ((diagonal_mem_unipotentRadicalPoints_iff P γ).mp hγ) x) g

end AdelicPoints

end TauCeti
