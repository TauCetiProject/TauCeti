/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.CenterCoeff
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Unipotent
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.MatrixQuotient
import TauCeti.Topology.Algebra.Group.Quotient.Periodic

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

* `TauCeti.IsotropicSplitting.centerCoeff_pairWeilRep_eq_tsum`: the Fourier coefficient at `j β`
  along the centre of the kernel at `(g, h)` is the sum of the terms `θ_ξ(f; g, h)` with
  `ξ* J_T ξ = β`.
* `TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_zero`: `θ_ξ(f; n(c, 0), 1)` is the value
  of `θ₀` at a Heisenberg translate of the matrix slice `f[x_T⁻¹ ξ]`.
* `TauCeti.IsotropicSplitting.adelicHeisenbergDatum_adelicUncurry_mul_eq_one`: the Heisenberg
  datum of `Hom(V₀, T)` is trivial on the maps `X a`, `X b` through an isotropic `X`.
* `TauCeti.FramedHermitianSpace.rationalVectors_hom_vec_mul_conjTranspose_mul_gram`: the rational
  vector `ξ q* J₀` of `Hom(V₀, T)` in frame coordinates.
* `TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_add_of_isotropic`: for isotropic `ξ`, the
  term `θ_ξ(f; n(x₀⁻¹ c, 0), 1)` is invariant under `c ↦ c + γ` for `γ` over `E`.
* `TauCeti.IsotropicSplitting.norm_thetaTerm_adelicUnipotent_zero_le`,
  `TauCeti.IsotropicSplitting.continuous_thetaTerm_adelicUnipotent_zero` and
  `TauCeti.IsotropicSplitting.summable_norm_homSlice_inv_frame_mul_map`: the terms along the radical
  are continuous and bounded by `‖θ₀‖ ‖f[x_T⁻¹ ξ]‖`, and these bounds are summable.
* `AddSubgroup.hasSum_quotientMean`: means over a compact quotient commute with sums of continuous
  periodic functions dominated by a summable family.
* `TauCeti.IsotropicSplitting.hasSum_radicalThetaTerm`: the constant term of the theta kernel at
  `1` is `∑_ξ CT_ξ(f)`, and `TauCeti.IsotropicSplitting.radicalThetaTerm_eq_zero_of_ne`: `CT_ξ(f)`
  vanishes for anisotropic `ξ`.

For one isotropic line in `V` (`p = Unit`) and the target `T = V′`, this is the expansion of the
constant term of the theta kernel along the line over the rational vectors of `V′`.

## References

S. Rallis, *On the Howe duality conjecture*, Compositio Math. 51 (1984), Theorem I.1.1, and, for
unitary groups, C. Wu, *Irreducibility of theta lifting for unitary groups*, J. Number Theory 133
(2013), Proposition 3.1.

## Attribution

Ported from `New.Exchange.constTermAt`, `New.Exchange.constTermAt_eq_integral` and
`New.Exchange.hasSum_constTermAt` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the splitting is along one line, the mean over the
radical is an integral against the product of the quotient measures, and the vanishing of the
terms of anisotropic vectors comes from the mean of a character over the centre; here `p` is any
finite type, the means are the iterated means over the two compact quotients, and the mean over
the centre is the Fourier coefficient at `0` (`TauCeti.IsotropicSplitting.centerCoeff`).
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

namespace AddSubgroup

open MeasureTheory

/-- **Term-by-term mean over a compact quotient.** Let `H` be a subgroup of a commutative
topological group `G` with `G ⧸ H` compact, and `(A i)` a family of continuous `H`-periodic
functions on `G` with `‖A i x‖ ≤ b i` for a summable family `b`. Then the means over `G ⧸ H` of the
`A i` sum to the mean of `∑ i, A i`. -/
theorem hasSum_quotientMean {ι G F : Type*} [Countable ι] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (H : AddSubgroup G) [CompactSpace (G ⧸ H)] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F] {A : ι → G → F} {b : ι → ℝ}
    (h_cont : ∀ i, Continuous (A i)) (h_per : ∀ i, ∀ x, ∀ h ∈ H, A i (x + h) = A i x)
    (h_le : ∀ i x, ‖A i x‖ ≤ b i) (h_sum : Summable b) :
    HasSum (fun i ↦ H.quotientMean (A i)) (H.quotientMean fun x ↦ ∑' i, A i x) := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have h_sum_per : ∀ x, ∀ h ∈ H, ∑' i, A i (x + h) = ∑' i, A i x := fun x h hh ↦
    tsum_congr fun i ↦ h_per i x h hh
  have h_int := hasSum_integral_of_dominated_convergence (μ := Measure.addHaarMeasure ⊤)
    (F := fun i q ↦ QuotientAddGroup.liftPeriodic H (A i) (h_per i) q)
    (f := QuotientAddGroup.liftPeriodic H (fun x ↦ ∑' i, A i x) h_sum_per) (fun i _ ↦ b i)
    (fun i ↦ (QuotientAddGroup.continuous_liftPeriodic (h_cont i) (h_per i)).aestronglyMeasurable)
    (fun i ↦ .of_forall fun q ↦ by
      induction q using QuotientAddGroup.induction_on with
      | H x => rw [QuotientAddGroup.liftPeriodic_mk]; exact h_le i x)
    (.of_forall fun _ ↦ h_sum) (integrable_const _)
    (.of_forall fun q ↦ by
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        simp only [QuotientAddGroup.liftPeriodic_mk]
        exact (Summable.of_norm_bounded h_sum fun i ↦ h_le i x).hasSum)
  rw [← quotientMean_eq_integral_lift H (Measure.addHaarMeasure ⊤)] at h_int
  simpa only [← quotientMean_eq_integral_lift H (Measure.addHaarMeasure ⊤) (h_per _)] using h_int

end AddSubgroup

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

open scoped Classical in
/-- The **term of `ξ` in the constant term** of the theta kernel along `D`, for a rational
`n′ × p` matrix `ξ`: `0` unless `ξ` is isotropic, `ξ* J_T ξ = 0`, and then the mean over
`c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` of the term `θ_ξ(f; n(x₀⁻¹ c, 0), 1)` of the kernel, that is
the mean of the term of `ξ` over the unipotent radical of `D` modulo its centre and its rational
points. -/
def radicalThetaTerm (ξ : Matrix n' p E) (f : W.spaceOfData (pairSigns s' s)) : ℂ :=
  if ξᴴ * T.gram * ξ = 0 then
    (principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
      D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
          (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
            ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0) ξ 1
  else 0

open scoped Classical in
/-- The definition of the term `CT_ξ(f)`. -/
theorem radicalThetaTerm_def (ξ : Matrix n' p E) (f : W.spaceOfData (pairSigns s' s)) :
    D.radicalThetaTerm T W μ θ θ₀ a b h₄ h₇ ξ f =
      if ξᴴ * T.gram * ξ = 0 then
        (principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
          D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
            (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
              (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1,
                ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2) 0) ξ 1
      else 0 :=
  (rfl)

/-- The term `CT_ξ(f)` of an anisotropic rational matrix, `ξ* J_T ξ ≠ 0`, is `0`. -/
theorem radicalThetaTerm_eq_zero_of_ne {ξ : Matrix n' p E} (hξ : ξᴴ * T.gram * ξ ≠ 0)
    (f : W.spaceOfData (pairSigns s' s)) : D.radicalThetaTerm T W μ θ θ₀ a b h₄ h₇ ξ f = 0 := by
  classical
  simp only [radicalThetaTerm_def, hξ, ↓reduceIte]

section Phase

omit [DecidableEq p] in
/-- The adelic Heisenberg datum of the signs `(i, k) ↦ s′_i s₀_k` is trivial on two adelic
`n′ × n₀` matrices `X a` and `X b` through a common adelic `n′ × p` matrix `X` with
`X* diag(s′) X = 0` at the infinite places and `X* X = 0` at the finite places. -/
theorem adelicHeisenbergDatum_adelicUncurry_mul_eq_one (t : E) (ht : t ∈ skewAdjoint E)
    {X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]}
    (hX₁ : X.1ᴴ * diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1 = 0)
    (hX₂ : X.2ᴴ * X.2 = 0) (a b : Matrix p n₀ (InfiniteAdeleRing E) × Matrix p n₀ 𝔸ᶠ[E]) :
    adelicHeisenbergDatum (n' × n₀) t ht (pairSigns s' s₀)
      (adelicUncurry E n' n₀ (X.1 * a.1, X.2 * a.2))
      (adelicUncurry E n' n₀ (X.1 * b.1, X.2 * b.2)) = 1 := by
  rw [adelicHeisenbergDatum_apply, adelicUncurry_apply, adelicUncurry_apply, diagonal_pairSigns]
  simp only [kronecker_mulVec_vec, star_vec_dotProduct_vec]
  -- Both traces are traces of products through `X* ε X`, which vanishes.
  have h₁ : ((X.1 * b.1)ᵀᴴ * ((diagonal fun c ↦ ((s₀ c : ℤ) : InfiniteAdeleRing E)) *
      (X.1 * a.1)ᵀ * (diagonal fun r ↦ ((s' r : ℤ) : InfiniteAdeleRing E))ᵀ)).trace = 0 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.trace_transpose]
    simp only [transpose_mul, transpose_transpose]
    rw [Matrix.trace_mul_comm]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.1ᴴ, ← Matrix.mul_assoc (X.1ᴴ * _), hX₁, Matrix.zero_mul,
      Matrix.mul_zero, trace_zero]
  have h₂ : ((X.2 * b.2)ᵀᴴ * (X.2 * a.2)ᵀ).trace = 0 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.trace_transpose]
    simp only [transpose_mul, transpose_transpose]
    rw [Matrix.trace_mul_comm]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.2ᴴ, hX₂, Matrix.zero_mul, Matrix.mul_zero, trace_zero]
  rw [h₁, h₂, mul_zero, mul_zero, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one, Circle.coe_one,
    mul_one]

omit [DecidableEq p] in
variable (V₀) in
/-- **Rational vectors of `Hom(V₀, T)` from pairs of rational matrices.** For rational matrices
`ξ ∈ M_{n′ × p}(E)` and `q ∈ M_{n₀ × p}(E)`, the rational vector of `Hom(V₀, T)` given by the
matrix `ξ q* J₀` has frame coordinates `X Y* ε₀` at the infinite places and `X Y*` at the finite
places, where `X = x_T⁻¹ ξ`, `Y = x₀⁻¹ q` and `ε₀ = diag(s₀)`. -/
theorem _root_.TauCeti.FramedHermitianSpace.rationalVectors_hom_vec_mul_conjTranspose_mul_gram
    (ξ : Matrix n' p E) (q : Matrix n₀ p E) :
    (V₀.hom T).rationalVectors (vec (ξ * qᴴ * V₀.gram)ᵀ) = adelicUncurry E n' n₀
      ((((T.frame.1⁻¹ : GL n' (InfiniteAdeleRing E)) :
          Matrix n' n' (InfiniteAdeleRing E)) * ξ.map (algebraMap E (InfiniteAdeleRing E))) *
          ((((V₀.frame.1⁻¹ : GL n₀ (InfiniteAdeleRing E)) :
              Matrix n₀ n₀ (InfiniteAdeleRing E)) * q.map (algebraMap E (InfiniteAdeleRing E)))ᴴ *
            diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E))),
        (((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) * ξ.map (algebraMap E 𝔸ᶠ[E])) *
          (((V₀.frame.2⁻¹ : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) * q.map (algebraMap E 𝔸ᶠ[E]))ᴴ) := by
  have hv := adelicUncurry_map (ξ * qᴴ * V₀.gram)
  have h1 : ∀ {R : Type} [Semiring R] (P : Matrix (n' × n₀) (n' × n₀) R),
      P = P * ((1 : Matrix n' n' R) ⊗ₖ (1 : Matrix n₀ n₀ R)ᵀ) := fun P ↦ by
    rw [transpose_one, one_kronecker_one, Matrix.mul_one]
  have hv₁ : algebraMap E (InfiniteAdeleRing E) ∘ vec (ξ * qᴴ * V₀.gram)ᵀ =
      (adelicUncurry E n' n₀ ((ξ * qᴴ * V₀.gram).map (algebraMap E _),
        (ξ * qᴴ * V₀.gram).map (algebraMap E _))).1 := by rw [hv]
  have hv₂ : algebraMap E 𝔸ᶠ[E] ∘ vec (ξ * qᴴ * V₀.gram)ᵀ =
      (adelicUncurry E n' n₀ ((ξ * qᴴ * V₀.gram).map (algebraMap E _),
        (ξ * qᴴ * V₀.gram).map (algebraMap E _))).2 := by rw [hv]
  rw [rationalVectors_apply, hv₁, hv₂,
    h1 (((V₀.hom T).frame.1⁻¹ : GL (n' × n₀) (InfiniteAdeleRing E)) :
      Matrix (n' × n₀) (n' × n₀) (InfiniteAdeleRing E)),
    h1 (((V₀.hom T).frame.2⁻¹ : GL (n' × n₀) 𝔸ᶠ[E]) : Matrix (n' × n₀) (n' × n₀) 𝔸ᶠ[E]),
    mulVec_inv_frame_hom_mul_kronecker]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [Matrix.map_mul, conjTranspose_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, conjTranspose_map _ fun x ↦ algebraMap_star_comm x]
    rw [← star_eq_conjTranspose, V₀.star_inv_frame_fst_mul_diagonal]
  · simp only [Matrix.map_mul, conjTranspose_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, conjTranspose_map _ fun x ↦ algebraMap_star_comm x]
    rw [← star_eq_conjTranspose, V₀.star_inv_frame_snd]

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

end Phase

section Center

variable {θ θ₀} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **Fourier coefficients of the theta kernel along the centre as sums over a Gram fibre.** For
every `β ∈ M_p(E)`, the Fourier coefficient at `j β` along the centre of the radical of `D` of the
theta kernel `k ↦ θ(ω_{a,b}(k, h) f)`, at `g`, is the sum of the terms `θ_ξ(f; g, h)` over the
rational `n′ × p` matrices `ξ` with `ξ* J_T ξ = β`. Here `j` is the imaginary unit of the Weil
data, `θ` is invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of
`Hom(V₀, T)` for a right-invariant probability measure on its core quotient, and `μ` is a
right-invariant probability measure. -/
theorem centerCoeff_pairWeilRep_eq_tsum (f : W.spaceOfData (pairSigns s' s))
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s') (β : Matrix p p E) :
    D.centerCoeff (W.j • β) (fun k ↦ θ (W.pairWeilRep s s' a b h₄ h₇ (k, h) f)) g =
      ∑' ξ : {ξ : Matrix n' p E | ξᴴ * T.gram * ξ = β},
        D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h := by
  -- As for `centerCoeff_integral_eq_tsum`: the character of the coefficient is the inverse of that
  -- of `-j β`, and the term of `ξ` carries the character of `-j ξ* J_T ξ`.
  have h_neg (L : Matrix p p E) (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
      (adeleAddChar E ((L.map (algebraMap E _) * M.1).trace,
        (L.map (algebraMap E _) * M.2).trace) : ℂ) =
        (adeleAddChar E (((-L).map (algebraMap E _) * M.1).trace,
          ((-L).map (algebraMap E _) * M.2).trace) : ℂ)⁻¹ := by
    rw [← Circle.coe_inv, ← AddChar.map_neg_eq_inv]
    refine congrArg (fun x ↦ (adeleAddChar E x : ℂ)) (Prod.ext ?_ ?_) <;>
      simp only [Matrix.map_neg _ (map_neg (algebraMap E (InfiniteAdeleRing E))),
        Matrix.map_neg _ (map_neg (algebraMap E 𝔸ᶠ[E])), Matrix.neg_mul, trace_neg,
        AdeleRing.fst_neg, AdeleRing.snd_neg, neg_neg]
  have h_fibre : {ξ : Matrix n' p E | -(W.j • (ξᴴ * T.gram * ξ)) = -(W.j • β)} =
      {ξ : Matrix n' p E | ξᴴ * T.gram * ξ = β} :=
    Set.ext fun ξ ↦ by simp only [Set.mem_ofPred_eq, neg_inj, smul_right_inj W.j_ne_zero]
  have h_sum : Summable fun ξ ↦ ‖D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h‖ := by
    obtain ⟨C, -, B, hC⟩ := D.exists_tsum_enorm_thetaTerm_le T W μ a b h₄ h₇ hθ hθ₀ g
    simpa only [toReal_eNorm] using
      ENNReal.summable_toReal ((hC f h).trans_lt ENNReal.ofReal_lt_top).ne
  rw [centerCoeff_def, ← h_fibre, ← quotientMean_inv_mul_tsum_adeleAddChar_trace_mul _ _ _ h_sum]
  congr with M
  rw [h_neg, (D.hasSum_thetaTerm T W μ a b h₄ h₇ hθ hθ₀ f (D.adelicCenter M * g) h).tsum_eq.symm]
  simp only [D.thetaTerm_adelicCenter_mul T W μ a b h₄ h₇ hθ hθ₀]

omit [IsProbabilityMeasure μ] in
include hθ hθ₀ in
/-- **The term of the kernel along the radical.** At the point `n(c, 0)` of the unipotent radical
of `D`, the term of the rational `n′ × p` matrix `ξ` is the value of `θ₀` at the Heisenberg
translate of the matrix slice `f[X]`, `X = x_T⁻¹ ξ`, by the adelic `n′ × n₀` matrix `X c* ε₀`:
`θ_ξ(f; n(c, 0), 1) = θ₀(ϱ(X c* ε₀) f[X])`, where `ε₀` is `diag(s₀)` at the infinite places and
`1` at the finite places. Here `θ` is invariant under the rational vectors of `Hom(V, T)`, `θ₀` is
a theta functional of `Hom(V₀, T)` for a right-invariant probability measure on its core quotient,
and `μ` is right-invariant. -/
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

omit [IsProbabilityMeasure μ] in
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
  -- The translate by `q` is the rational vector `ξ q* J₀` of `Hom(V₀, T)`.
  have hrat := V₀.rationalVectors_hom_vec_mul_conjTranspose_mul_gram T ξ q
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
  rw [D.thetaTerm_adelicUnipotent_zero T W μ a b h₄ h₇ hθ hθ₀,
    D.thetaTerm_adelicUnipotent_zero T W μ a b h₄ h₇ hθ hθ₀, ← hX, hsplit,
    adelicUncurry_mul_conjTranspose_add X, ← hrat, dataHeisenbergRep_eq,
    hθ₀.isLatticeInvariant.apply_heisenbergRep_add, hrat]
  dsimp only
  rw [hβ, one_mul]

omit [IsProbabilityMeasure μ] in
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

omit [IsProbabilityMeasure μ] in
include hθ hθ₀ in
/-- **Continuity of the term of the kernel along the radical.** The term `θ_ξ(f; n(c, 0), 1)` of
a rational `n′ × p` matrix `ξ` is continuous in the adelic matrix `c`. The hypotheses on `θ`, `θ₀`
and `μ` are those of `TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_zero`. -/
theorem continuous_thetaTerm_adelicUnipotent_zero (ξ : Matrix n' p E)
    (f : W.spaceOfData (pairSigns s' s)) :
    Continuous fun c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E] ↦
      D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c 0) ξ 1 := by
  simp only [D.thetaTerm_adelicUnipotent_zero T W μ a b h₄ h₇ hθ hθ₀, adelicUncurry_apply]
  refine θ₀.continuous.comp (HeisenbergDatum.Representation.continuous_apply_apply _
    ((continuous_pi fun _ ↦ ?_).prodMk (continuous_pi fun _ ↦ ?_)) continuous_const) <;>
    simp only [vec] <;> fun_prop

omit [IsProbabilityMeasure μ] in
include h₄ h₇ hθ hθ₀ in
/-- **Summability of the matrix slices.** The norms `‖f[x_T⁻¹ ξ]‖` of the matrix slices of `f`
along the rational `n′ × p` matrices `ξ` are summable. Here `θ` is invariant under the rational
vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a right-invariant
probability measure on its core quotient, and `μ` is right-invariant. -/
theorem summable_norm_homSlice_inv_frame_mul_map (f : W.spaceOfData (pairSigns s' s)) :
    Summable fun ξ : Matrix n' p E ↦ ‖D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f‖ := by
  have hv : Function.Injective fun ξ : Matrix n' p E ↦ vec ξᵀ :=
    vec_bijective.injective.comp (transposeAddEquiv n' p E).injective
  refine (((D.homSource T).isMixedLaw_slice W μ hθ hθ₀).summable_norm_rationalVectors W h₄ h₇
    f).comp_injective hv |>.congr fun ξ ↦ ?_
  simp only [Function.comp_apply, homSlice_inv_frame_mul_map]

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
    (D.summable_norm_homSlice_inv_frame_mul_map T W μ h₄ h₇ hθ hθ₀ f).mul_left ‖θ₀‖
  have h_cont (ξ : Matrix n' p E) : Continuous (A ξ) :=
    (D.continuous_thetaTerm_adelicUnipotent_zero T W μ a b h₄ h₇ hθ hθ₀ ξ f).comp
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
  simp only [h_inner]
  have h_ind : (fun ξ ↦ D.radicalThetaTerm T W μ θ θ₀ a b h₄ h₇ ξ f) =
      S.indicator fun ξ ↦ H.quotientMean (A ξ) := funext fun ξ ↦ by
    classical
    rw [radicalThetaTerm_def, Set.indicator_apply]
    exact if_congr Iff.rfl rfl rfl
  rw [h_ind]
  exact hasSum_subtype_iff_indicator.mp h_int

end Center

end IsotropicSplitting

end TauCeti
