/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.CenterCoeff
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RankOneMap
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Bound
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Unipotent
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact

/-!
# The constant term of the theta kernel along an isotropic splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` (signs `s` on `n`) over `V₀`
(signs `s₀` on `n₀`, frame `x₀`) along `p`, `T = (J_T, x_T)` a framed hermitian space of signs `s′`
on `n′`, and `W` Weil data with imaginary unit `j`. The unipotent radical of the stabiliser of the
isotropic frame of `D` consists of the elements `z_D(M) n(x₀⁻¹ c, 0)`, for adelic matrices
`M ∈ M_p(𝔸)` and `c ∈ M_{n₀ × p}(𝔸)` (`TauCeti.IsotropicSplitting.adelicCenter`,
`TauCeti.IsotropicSplitting.adelicUnipotent`); its rational points are those with `M` and `c` over
`E`. The **constant term** of a function `F` on `G(s)` at `g` is the mean of
`F(z_D(M) n(x₀⁻¹ c, 0) g)` over `M ∈ M_p(𝔸) / M_p(E)` and `c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)`:
the mean over `c` of the Fourier coefficient at `0` along the centre
(`TauCeti.IsotropicSplitting.centerCoeff`).

For the theta kernel `θ(ω_{a,b}(g, h) f)` of the pair, the constant term at `g = 1` is the sum,
over the rational `n′ × p` matrices `ξ`, of the terms `CT_ξ(f)`
(`TauCeti.IsotropicSplitting.radicalThetaTerm`): `CT_ξ(f)` vanishes unless `ξ` is isotropic,
`ξ* J_T ξ = 0`, and is then the mean over `c` of the term `θ_ξ(f; n(x₀⁻¹ c, 0), 1)` of the kernel
(`TauCeti.IsotropicSplitting.thetaTerm`), that is the mean of the term of `ξ` over the radical
modulo its centre and its rational points.

## Main definitions

* `TauCeti.IsotropicSplitting.radicalThetaTerm`: the term `CT_ξ(f)`.

## Main results

* `TauCeti.IsotropicSplitting.radicalThetaTerm_eq_zero_of_ne` and
  `TauCeti.IsotropicSplitting.radicalThetaTerm_of_isotropic`: `CT_ξ(f)` vanishes for anisotropic
  `ξ` and is the mean of the term of `ξ` along the radical for isotropic `ξ`.
* `TauCeti.IsotropicSplitting.radicalThetaTerm_zero`: `CT_0(f)` is the value of `θ₀` at the zero
  term of `f`.
* `TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_zero`: `θ_ξ(f; n(c, 0), 1)` is the value
  of `θ₀` at a Heisenberg translate of the matrix slice `f[x_T⁻¹ ξ]`.
* `TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_add_of_isotropic`: for isotropic `ξ`, the
  term `θ_ξ(f; n(x₀⁻¹ c, 0), 1)` is invariant under `c ↦ c + γ` for `γ` over `E`.
* `TauCeti.IsotropicSplitting.norm_thetaTerm_adelicUnipotent_zero_le` and
  `TauCeti.IsotropicSplitting.continuous_thetaTerm_adelicUnipotent_zero`: the terms along the
  radical are continuous and bounded by `‖θ₀‖ ‖f[x_T⁻¹ ξ]‖`.
* `TauCeti.IsotropicSplitting.hasSum_radicalThetaTerm`: the constant term of the theta kernel at
  `1` is `∑_ξ CT_ξ(f)`.
* `TauCeti.IsotropicSplitting.exists_norm_le_adelicUnipotent_mul`: the kernel of a target-bounded
  datum is bounded on `n(c, b) g`, uniformly in `c`, `b` and the second variable.
* `TauCeti.IsotropicSplitting.quotientMean_centerCoeff_thetaIntegral`: for a target-bounded datum
  `f` and a finite measure `ν`, the constant term at `g` of the theta integral
  `k ↦ ∫ θ(ω_{a,b}(k, h) f) dν(h)` is `∫ ∑_ξ CT_ξ(ω_{a,b}(g, h) f) dν(h)`.

The proof combines the Gram-fibre expansion of the Fourier coefficients of the kernel along the
centre (`TauCeti.IsotropicSplitting.centerCoeff_pairWeilRep_eq_tsum`), the trivial Heisenberg
phase along isotropic directions (`TauCeti.adelicHeisenbergDatum_adelicUncurry_mul_eq_one`), the
summability of the matrix slices
(`TauCeti.IsotropicSplitting.summable_norm_homSlice_inv_frame_mul_map`) and term-by-term means
over compact quotients (`AddSubgroup.hasSum_quotientMean`).

For one isotropic line in `V` (`p = Unit`) and the target `T = V′`, this is the expansion of the
constant term of the theta kernel along the line over the rational vectors of `V′`.

## References

S. Rallis, *On the Howe duality conjecture*, Compositio Math. 51 (1984), Theorem I.1.1, and, for
unitary groups, C. Wu, *Irreducibility of theta lifting for unitary groups*, J. Number Theory 133
(2013), Proposition 3.1.

## Attribution

Ported from `New.Exchange.constTermAt`, `New.Exchange.constTermAt_eq_integral`,
`New.Exchange.hasSum_constTermAt` and `New.Exchange.integral_thetaIntegral_lineRadical` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the splitting is along one line, the mean over the
radical is an integral against the product of the quotient measures, and the vanishing of the
terms of anisotropic vectors comes from the mean of a character over the centre; here `p` is any
finite type, the means are the iterated means over the two compact quotients, and the mean over
the centre is the Fourier coefficient at `0` (`TauCeti.IsotropicSplitting.centerCoeff`). For the
theta integral, the measure on the second group is any finite measure, and the exchange of the
means with the integral is `AddSubgroup.quotientMean_integral`.
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ)
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The **term of `ξ` in the constant term** of the theta kernel along `D`, for a rational
`n′ × p` matrix `ξ`: `0` unless `ξ` is isotropic, `ξ* J_T ξ = 0`, and then the mean over
`c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` of the term `θ_ξ(f; n(x₀⁻¹ c, 0), 1)` of the kernel, that is
the mean of the term of `ξ` over the unipotent radical of `D` modulo its centre and its rational
points. -/
def radicalThetaTerm (ξ : Matrix n' p E) (f : W.spaceOfData (pairSigns s' s)) : ℂ :=
  {ξ : Matrix n' p E | ξᴴ * T.gram * ξ = 0}.indicator (fun ξ ↦
    (principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
      D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
          (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
            ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0) ξ 1) ξ

/-- The definition of the term `CT_ξ(f)`. -/
theorem radicalThetaTerm_def (ξ : Matrix n' p E) (f : W.spaceOfData (pairSigns s' s)) :
    D.radicalThetaTerm T W μ θ θ₀ a b h₄ h₇ ξ f =
      {ξ : Matrix n' p E | ξᴴ * T.gram * ξ = 0}.indicator (fun ξ ↦
        (principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
          D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
            (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
              (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
                ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0) ξ 1) ξ :=
  (rfl)

/-- The term `CT_ξ(f)` of an anisotropic rational matrix, `ξ* J_T ξ ≠ 0`, is `0`. -/
@[simp]
theorem radicalThetaTerm_eq_zero_of_ne {ξ : Matrix n' p E} (hξ : ξᴴ * T.gram * ξ ≠ 0)
    (f : W.spaceOfData (pairSigns s' s)) : D.radicalThetaTerm T W μ θ θ₀ a b h₄ h₇ ξ f = 0 :=
  Set.indicator_of_notMem hξ _

/-- The term `CT_ξ(f)` of an isotropic rational matrix, `ξ* J_T ξ = 0`, is the mean over
`c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` of the term `θ_ξ(f; n(x₀⁻¹ c, 0), 1)`. -/
theorem radicalThetaTerm_of_isotropic {ξ : Matrix n' p E} (hξ : ξᴴ * T.gram * ξ = 0)
    (f : W.spaceOfData (pairSigns s' s)) :
    D.radicalThetaTerm T W μ θ θ₀ a b h₄ h₇ ξ f =
      (principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
        D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
          (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
            (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
              ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0) ξ 1 :=
  Set.indicator_of_mem hξ _

section Additive

omit [Fintype n'] [DecidableEq n'] [DecidableEq p] in
/-- The adelic `n′ × n₀` matrix `X u* ε₀` (infinite places), `X u*` (finite places) is additive in
the adelic `n₀ × p` matrix `u`. -/
private theorem adelicUncurry_mul_conjTranspose_add
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (u v : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) :
    adelicUncurry E n' n₀ (X.1 * ((u + v).1ᴴ *
        diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E))), X.2 * (u + v).2ᴴ) =
      adelicUncurry E n' n₀ (X.1 * (u.1ᴴ *
        diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E))), X.2 * u.2ᴴ) +
      adelicUncurry E n' n₀ (X.1 * (v.1ᴴ *
        diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E))), X.2 * v.2ᴴ) := by
  rw [← map_add]
  congr 1
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Matrix.mul_add, conjTranspose_add,
      Matrix.add_mul]

end Additive

section Continuity

/-- **Continuity of the term of the kernel along the radical.** The term `θ_ξ(f; n(c, 0), 1)` of
a rational `n′ × p` matrix `ξ` is continuous in the adelic matrix `c`. -/
theorem continuous_thetaTerm_adelicUnipotent_zero (ξ : Matrix n' p E)
    (f : W.spaceOfData (pairSigns s' s)) :
    Continuous fun c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E] ↦
      D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c 0) ξ 1 := by
  -- The continuity of `c ↦ n(c, 0)`, for `fun_prop`.
  have := (D.continuous_adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j).comp
    (continuous_id.prodMk (continuous_const (y := 0)))
  simp only [thetaTerm_def]
  fun_prop

end Continuity

section Radical

variable {θ θ₀} [μ.IsAddRightInvariant] (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **The term of the kernel along the radical.** At the point `n(c, 0)` of the unipotent radical
of `D`, the term of the rational `n′ × p` matrix `ξ` is the value of `θ₀` at the Heisenberg
translate of the matrix slice `f[X]`, `X = x_T⁻¹ ξ`, by the adelic `n′ × n₀` matrix `X c* ε₀`:
`θ_ξ(f; n(c, 0), 1) = θ₀(ϱ(X c* ε₀) f[X])`, where `ε₀` is `diag(s₀)` at the infinite places and
`1` at the finite places. Here `θ` is invariant under the rational vectors of `Hom(V, T)`, `θ₀` is
a theta functional of `Hom(V₀, T)` for a finite right-invariant measure on its core quotient, and
`μ` is right-invariant. -/
theorem thetaTerm_adelicUnipotent_zero (ξ : Matrix n' p E) (f : W.spaceOfData (pairSigns s' s))
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) :
    D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c 0) ξ 1 =
      θ₀ (W.dataHeisenbergRep (pairSigns s' s₀) (adelicUncurry E n' n₀
        ((((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
            (c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E))),
          (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) * c.2ᴴ))
        (D.homSlice T W μ θ θ₀
          (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
            ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f)) := by
  rw [thetaTerm_def, D.homSlice_pairWeilRep_adelicUnipotent T W μ hθ hθ₀ h₄ h₇ a b]
  simp only [Prod.fst_zero, Prod.snd_zero, Matrix.zero_mul, trace_zero, mul_zero,
    AddChar.map_zero_eq_one, Circle.coe_one, one_mul, one_smul, Matrix.mul_assoc]

include hθ hθ₀ in
/-- **The term of an isotropic matrix is periodic along the radical.** For a rational `n′ × p`
matrix `ξ` with `ξ* J_T ξ = 0`, the term `θ_ξ(f; n(x₀⁻¹ c, 0), 1)` of the theta kernel is
unchanged when `c` is translated by a matrix over `E`. The hypotheses on `θ`, `θ₀` and `μ` are
those of `TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_zero`. -/
theorem thetaTerm_adelicUnipotent_add_of_isotropic {ξ : Matrix n' p E}
    (hξ : ξᴴ * T.gram * ξ = 0) (f : W.spaceOfData (pairSigns s' s))
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    {γ : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]}
    (hγ : γ ∈ principalMatrixProdSubgroup E n₀ p) :
    D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
          (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * (c + γ).1,
            ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * (c + γ).2) 0) ξ 1 =
      D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
          (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
            ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0) ξ 1 := by
  obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup E).1 hγ
  set X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E] :=
    (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
      ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) with hX
  -- `ξ` is isotropic in the frame coordinates of `T`.
  have hG := congrArg (Matrix.prodEquiv _ _ _ _) (T.pairing_rationalFrameCoords ξ ξ)
  rw [Equiv.apply_symm_apply, prodEquiv_map_algebraMap, hξ] at hG
  simp only [rationalFrameCoords_fst, rationalFrameCoords_snd, Prod.mk.injEq,
    Matrix.map_zero _ (map_zero _)] at hG
  have hX₁ : X.1ᴴ * diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1 = 0 := by
    simpa only [hX, coe_units_inv] using hG.1
  have hX₂ : X.2ᴴ * X.2 = 0 := by simpa only [hX, coe_units_inv] using hG.2
  set d : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E] :=
    (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * q.map (algebraMap E _),
      ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * q.map (algebraMap E _)) with hd
  -- The translate by `q` is the rational vector `ξ q* J₀` of `Hom(V₀, T)`; this is the one place
  -- where `X` and `d` are unfolded, by definitional unfolding in the type ascription.
  have hrat : (V₀.hom T).rationalVectors (vec (ξ * qᴴ * V₀.gram)ᵀ) =
      adelicUncurry E n' n₀ (X.1 * (d.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E))),
        X.2 * d.2ᴴ) :=
    V₀.rationalVectors_hom_vec_mul_conjTranspose_mul_gram T ξ q
  -- So the translate of `c` adds the rational vector, which the lattice invariance of `θ₀` absorbs
  -- with the trivial phase of `adelicHeisenbergDatum_adelicUncurry_mul_eq_one`.
  have hsplit : ((((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) *
        (c + (q.map (algebraMap E _), q.map (algebraMap E _))).1,
      ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) *
        (c + (q.map (algebraMap E _), q.map (algebraMap E _))).2) :
        Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) =
      (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
        ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) + d := by
    simp only [hd, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Matrix.mul_add]
  have hβ := adelicHeisenbergDatum_adelicUncurry_mul_eq_one (s₀ := s₀) (W.j / 2)
    W.half_j_mem_skewAdjoint
    hX₁ hX₂ ((((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1)ᴴ *
        diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)),
      (((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2)ᴴ)
    (d.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)), d.2ᴴ)
  dsimp only at hβ
  -- Translation by the rational vector multiplies the lattice-invariant `θ₀` by the phase.
  have hadd := hθ₀.isLatticeInvariant.apply_heisenbergRep_add (vec (ξ * qᴴ * V₀.gram)ᵀ)
  rw [hrat] at hadd
  rw [D.thetaTerm_adelicUnipotent_zero T W μ a b h₄ h₇ hθ hθ₀,
    D.thetaTerm_adelicUnipotent_zero T W μ a b h₄ h₇ hθ hθ₀, ← hX, hsplit,
    adelicUncurry_mul_conjTranspose_add X, dataHeisenbergRep_eq, hadd, hβ, one_mul]

include hθ hθ₀ in
/-- **Bound on the term of the kernel along the radical.** The term `θ_ξ(f; n(c, 0), 1)` of the
rational `n′ × p` matrix `ξ` is bounded by `‖θ₀‖ ‖f[x_T⁻¹ ξ]‖`, uniformly in `c`. The hypotheses
on `θ`, `θ₀` and `μ` are those of `TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_zero`. -/
theorem norm_thetaTerm_adelicUnipotent_zero_le (ξ : Matrix n' p E)
    (f : W.spaceOfData (pairSigns s' s))
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) :
    ‖D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c 0) ξ 1‖ ≤
      ‖θ₀‖ * ‖D.homSlice T W μ θ θ₀
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f‖ := by
  rw [D.thetaTerm_adelicUnipotent_zero T W μ a b h₄ h₇ hθ hθ₀]
  exact (θ₀.le_opNorm _).trans_eq (by rw [HeisenbergDatum.Representation.norm_apply])

include hθ hθ₀ in
/-- **The term of the zero matrix.** `CT_0(f)` is the value of `θ₀` at the zero term of `f`, the
matrix slice of `f` at `0`. The hypotheses on `θ`, `θ₀` and `μ` are those of
`TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_zero`. -/
theorem radicalThetaTerm_zero (f : W.spaceOfData (pairSigns s' s)) :
    D.radicalThetaTerm T W μ θ θ₀ a b h₄ h₇ 0 f = θ₀ ((D.homSource T).zeroTerm W μ θ θ₀ f) := by
  rw [D.radicalThetaTerm_of_isotropic T W μ θ θ₀ a b h₄ h₇ (by simp)]
  simp only [D.thetaTerm_adelicUnipotent_zero T W μ a b h₄ h₇ hθ hθ₀,
    Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul, ← Prod.zero_eq_mk, map_zero,
    HeisenbergDatum.Representation.zero_apply, homSlice_zero, AddSubgroup.quotientMean_const]

end Radical

section Bound

open FramedHermitianSpace in
/-- **Kernels of target-bounded data are bounded along the unipotent radical.** For a theta kernel
`Θ` of `V` and a target-bounded datum `φ`, and for `g ∈ G(s)`, the kernel
`θ(ω(n(c, b) g, h) φ)` is bounded uniformly in the adelic matrices `c`, `b` and in `h`. -/
theorem exists_norm_le_adelicUnipotent_mul (j : Eˣ) (hj : star (j : E) = -j) {t : Type*}
    [Fintype t] [DecidableEq t] {σ : t → ℤˣ} {S : FramedHermitianSpace E σ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Θ : ThetaKernel V S X} {φ : X}
    (hφ : Θ.IsTargetBounded φ) (g : adelicUnitaryGroup E s) :
    ∃ C : ℝ, ∀ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
      (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (h : adelicUnitaryGroup E σ),
      ‖Θ.θ (Θ.ω (D.adelicUnipotent hj c b * g, h) φ)‖ ≤ C := by
  -- A rational point moves `n(c, b)` into a fixed compact set.
  obtain ⟨K, hK, hcover⟩ := D.exists_isCompact_adelicUnipotent_mul_mem hj
  obtain ⟨C, hC⟩ := hφ.exists_norm_le_of_isCompact (hK.image (continuous_mul_const g))
  refine ⟨C, fun c b h ↦ ?_⟩
  obtain ⟨y, z, hγ, hmem⟩ := hcover c b
  exact hC _ hγ _ ⟨_, hmem, mul_assoc _ _ g⟩ h

end Bound

section Center

variable {θ θ₀} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **The constant term of the theta kernel is the sum of the terms of the rational matrices.**
The constant term at `1` of the theta kernel `k ↦ θ(ω_{a,b}(k, 1) f)` along `D`, that is the mean
over `c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` of its Fourier coefficient at `0` along the centre at
`n(x₀⁻¹ c, 0)`, is `∑_ξ CT_ξ(f)`, the sum running over the rational `n′ × p` matrices `ξ`; the
term `CT_ξ(f)` vanishes unless `ξ* J_T ξ = 0`. The hypotheses on `θ`, `θ₀` and `μ` are those of
`TauCeti.IsotropicSplitting.centerCoeff_pairWeilRep_eq_tsum`. -/
theorem hasSum_radicalThetaTerm (f : W.spaceOfData (pairSigns s' s)) :
    HasSum (fun ξ ↦ D.radicalThetaTerm T W μ θ θ₀ a b h₄ h₇ ξ f)
      ((principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
        D.centerCoeff 0 (fun k ↦ θ (W.pairWeilRep s s' a b h₄ h₇ (k, 1) f))
          (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
            (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
              ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0)) := by
  let H := principalMatrixProdSubgroup E n₀ p
  let S : Set (Matrix n' p E) := {ξ | ξᴴ * T.gram * ξ = 0}
  -- The term of `ξ` along the radical, as a function of `c`.
  let A (ξ : Matrix n' p E) (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) : ℂ :=
    D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
      (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
        (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
          ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0) ξ 1
  -- Each term is bounded by `‖θ₀‖ ‖f[x_T⁻¹ ξ]‖`, and these bounds are summable (Wiener).
  let bound (ξ : Matrix n' p E) : ℝ := ‖θ₀‖ * ‖D.homSlice T W μ θ θ₀
    (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
      ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f‖
  have h_le (ξ : Matrix n' p E) (c) : ‖A ξ c‖ ≤ bound ξ :=
    D.norm_thetaTerm_adelicUnipotent_zero_le T W μ a b h₄ h₇ hθ hθ₀ ξ f _
  have h_summable : Summable bound :=
    (D.summable_norm_homSlice_inv_frame_mul_map T W μ h₄ h₇
      ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) f).mul_left ‖θ₀‖
  have h_cont (ξ : Matrix n' p E) : Continuous (A ξ) :=
    (D.continuous_thetaTerm_adelicUnipotent_zero T W μ θ θ₀ a b h₄ h₇ ξ f).comp
      ((continuous_const.matrix_mul continuous_fst).prodMk
        (continuous_const.matrix_mul continuous_snd))
  have h_per (ξ : S) : ∀ c, ∀ γ ∈ H, A ξ (c + γ) = A ξ c := fun c γ hγ ↦
    D.thetaTerm_adelicUnipotent_add_of_isotropic T W μ a b h₄ h₇ hθ hθ₀ ξ.property f c hγ
  -- The Fourier coefficient at `0` keeps the terms of the isotropic matrices.
  have h_inner (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) :
      D.centerCoeff 0 (fun k ↦ θ (W.pairWeilRep s s' a b h₄ h₇ (k, 1) f))
          (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
            (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
              ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0) =
        ∑' ξ : S, A ξ c := by
    simpa only [smul_zero] using D.centerCoeff_pairWeilRep_eq_tsum T W μ a b h₄ h₇ hθ hθ₀ f _ 1 0
  -- Integrate term by term over the compact quotient.
  have h_int := H.hasSum_quotientMean (A := fun ξ : S ↦ A ξ) (fun ξ ↦ h_cont ξ) h_per
    (fun ξ ↦ h_le ξ) (h_summable.subtype (· ∈ S))
  simp only [h_inner, radicalThetaTerm_def]
  exact hasSum_subtype_iff_indicator.mp h_int

include hθ hθ₀ in
/-- **The constant term of the theta integral.** Let `f` be target-bounded for the theta kernel of
the pair: `|θ(ω_{a,b}(k, h) f)| ≤ m(k)` for all `k ∈ G(s)` and `h ∈ G(s′)`, with `m` of moderate
growth. Then for every finite measure `ν` on `G(s′)` and every `g ∈ G(s)`, the constant term at
`g` along `D` of the theta integral `I(f)(k) = ∫ θ(ω_{a,b}(k, h) f) dν(h)`, that is the mean over
`c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` of its Fourier coefficient at `0` along the centre at
`n(x₀⁻¹ c, 0) g`, is `∫ ∑_ξ CT_ξ(ω_{a,b}(g, h) f) dν(h)`. The hypotheses on `θ`, `θ₀` and `μ` are
those of `TauCeti.IsotropicSplitting.hasSum_radicalThetaTerm`. -/
theorem quotientMean_centerCoeff_thetaIntegral (ν : Measure (adelicUnitaryGroup E s'))
    [IsFiniteMeasure ν] {f : W.spaceOfData (pairSigns s' s)}
    (hf : (W.pairThetaKernel a b h₄ h₇ hθ).IsTargetBounded f) (g : adelicUnitaryGroup E s) :
    (principalMatrixProdSubgroup E n₀ p).quotientMean (fun c ↦
        D.centerCoeff 0 ((W.pairThetaKernel a b h₄ h₇ hθ).thetaIntegral ν f)
          (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
            (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
              ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0 * g)) =
      ∫ h, ∑' ξ, D.radicalThetaTerm T W μ θ θ₀ a b h₄ h₇ ξ
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) ∂ν := by
  -- `N c = n(x₀⁻¹ c, 0)`, kept opaque.
  obtain ⟨N, hN_def⟩ : ∃ N : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E] →
      adelicUnitaryGroup E s, ∀ c, N c =
        D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
          (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
            ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0 := ⟨_, fun _ ↦ rfl⟩
  simp only [← hN_def]
  have hN : Continuous N := by
    simp only [funext hN_def]
    exact (D.continuous_adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j).comp
      (((continuous_const.matrix_mul continuous_fst).prodMk
        (continuous_const.matrix_mul continuous_snd)).prodMk continuous_const)
  -- The kernel `K M c h = θ(ω_{a,b}(z_D(M) n(x₀⁻¹ c, 0) g, h) f)`: continuous, invariant under
  -- the rational points of the centre, and bounded, since `z_D(M) n(x₀⁻¹ c, 0)` is a unipotent
  -- element.
  obtain ⟨K, hK_def⟩ : ∃ K : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] →
      Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E] → adelicUnitaryGroup E s' → ℂ,
      ∀ M c h, K M c h = θ (W.pairWeilRep s s' a b h₄ h₇ (D.adelicCenter M * (N c * g), h) f) :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hK : Continuous fun x : (Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) ×
      (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) × adelicUnitaryGroup E s' ↦
      K x.1 x.2.1 x.2.2 := by
    simp only [hK_def]
    fun_prop
  have hK_per (c h M) : ∀ γ ∈ principalMatrixProdSubgroup E p p, K (M + γ) c h = K M c h := by
    intro γ hγ
    obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup E).mp hγ
    rw [hK_def, hK_def, add_comm M, D.adelicCenter_add, mul_assoc]
    simpa only [one_mul] using W.apply_pairWeilRep_mul_of_mem_rationalPoints hθ
      (D.adelicCenter_mem_rationalPoints q) (one_mem _) _ h f
  obtain ⟨C, hC⟩ := D.exists_norm_le_adelicUnipotent_mul (Units.mk0 W.j W.j_ne_zero) W.star_j
    hf g
  have hK_le (M c h) : ‖K M c h‖ ≤ C := by
    obtain ⟨c', b', hcb⟩ : ∃ c' b', D.adelicCenter M * N c =
        D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c' b' :=
      ⟨_, _, by
        rw [D.adelicCenter_eq_adelicUnipotent_smul (j := Units.mk0 W.j W.j_ne_zero) W.star_j,
          hN_def]
        exact D.adelicUnipotent_mul_adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
          _ _ _ _⟩
    rw [hK_def, ← mul_assoc, hcb]
    simpa only [WeilData.pairThetaKernel_omega, WeilData.pairThetaKernel_theta] using hC c' b' h
  -- The kernel of `ω_{a,b}(g, h) f` at `k` is the kernel of `f` at `(k g, h)`.
  have hG (c h) : D.centerCoeff 0
      (fun k ↦ θ (W.pairWeilRep s s' a b h₄ h₇ (k, 1) (W.pairWeilRep s s' a b h₄ h₇ (g, h) f)))
        (N c) = (principalMatrixProdSubgroup E p p).quotientMean fun M ↦ K M c h := by
    simp only [centerCoeff_zero, ← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul,
      hK_def, mul_assoc]
  -- Exchange the mean over the centre with the integral over `h`.
  have h_inner (c) : D.centerCoeff 0 ((W.pairThetaKernel a b h₄ h₇ hθ).thetaIntegral ν f)
      (N c * g) = ∫ h, D.centerCoeff 0 (fun k ↦ θ (W.pairWeilRep s s' a b h₄ h₇ (k, 1)
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f))) (N c) ∂ν := by
    simp only [centerCoeff_zero, hG, ThetaKernel.thetaIntegral_def,
      WeilData.pairThetaKernel_omega, WeilData.pairThetaKernel_theta, ← hK_def]
    exact AddSubgroup.quotientMean_integral _ ν (F := fun M h ↦ K M c h)
      (hK.comp ((continuous_fst.prodMk (continuous_const.prodMk continuous_snd))))
      (fun M h γ hγ ↦ hK_per c h M γ hγ) (fun M h ↦ hK_le M c h)
  -- Exchange the mean over `c` with the integral over `h`, and expand each constant term.
  simp only [h_inner]
  rw [AddSubgroup.quotientMean_integral _ ν (C := C)
    (by
      simp only [Function.uncurry_def, hG]
      exact AddSubgroup.continuous_quotientMean _ (fun x M γ hγ ↦ hK_per x.1 x.2 M γ hγ)
        (hK.comp (continuous_snd.prodMk continuous_fst)))
    (fun c h γ hγ ↦ by
      simp only [hN_def, coe_units_inv]
      simpa only [mul_one] using D.centerCoeff_zero_adelicUnipotent_add
        (j := Units.mk0 W.j W.j_ne_zero) W.star_j (fun γ hγ k ↦ by
          simpa only [one_mul] using W.apply_pairWeilRep_mul_of_mem_rationalPoints hθ hγ
            (one_mem _) k 1 _) c hγ 1)
    fun c h ↦ (hG c h).symm ▸ AddSubgroup.norm_quotientMean_le _ fun M ↦ hK_le M c h]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simp only [hN_def]
  exact (D.hasSum_radicalThetaTerm T W μ a b h₄ h₇ hθ hθ₀ _).tsum_eq.symm

end Center

end IsotropicSplitting

end TauCeti
