/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RankOneMap
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.SubspaceMean.Approx
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.SupportCondition
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Short pairs and the decay estimate for the Weil representation of a pair

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, `S`, `T` hermitian spaces with adelic frames of signs `s` on `n`
and `s′` on `n′`, `a`, `b` automorphic characters of `U(1)`, and `ω_{a,b}` the Weil representation
of `G(s) × G(s′)` on the space of data of `Hom(S, T)` (`TauCeti.WeilData.pairWeilRep`).

A **short pair** at `(g, h)` for a bounded linear form `ℓ` and a function `Ψ` on finite adelic
maps, of size `(x, y, t)`, consists of rational vectors `d_i ∈ E^{n′}` (`i ∈ p`) and
`c_j ∈ E^n` (`j ∈ q`), lattice vectors of `T · h` and `S · g` of lengths at most `x` and `y`, with
`x y ≤ t`, such that the `d_i` or the `c_j` span an isotropic subspace, `ℓ` is invariant under the
Heisenberg operators of the maps `∑_j z_j ⟨c_j, ·⟩_S`, and either `d′* u c′ ≠ 0` whenever
`Ψ(u) ≠ 0`, where `d′` and `c′` are the matrices of the finite coordinates `(x_T h)_f⁻¹ d_i` and
`(x_S g)_f⁻¹ c_j`, or the mean of `ℓ ∘ ϱ` over the adelic points of the span of the rank-one maps
`d_i ⟨c_j, ·⟩_S` vanishes (`TauCeti.WeilData.IsShortPair`).

Along a short pair the rank-one maps `d_i ⟨c_j, ·⟩` are lattice vectors of `Hom(S, T)` moved by
`x ↦ h x g⁻¹`, of length at most `t`, spanning an isotropic subspace `Z`. The support condition,
or the vanishing of the mean of `ℓ`, makes the mean `Λ₀` over `Z(𝔸) / Z(E)` of
`Λ = a(det h) b(det g)⁻¹ ℓ` vanish on `ω(x ↦ h x g⁻¹) (v ⊗ Ψ·f₀)`, and the approximation of `Λ`
by `Λ₀` then bounds `ℓ(ω_{a,b}(g, h) (v ⊗ Ψ·f₀))` by `C ‖ℓ ∘ ω_{a,b}(g, h)‖ |t|^l M_l(v)`. When `ℓ`
grows at most like `(ρ H) ^ A` and short pairs of size `Z ρ (2 / H)` exist for `H > 2`, the gain
`H ^ (-N - A)` beats the growth: `|ℓ(ω_{a,b}(g, h) (v ⊗ Ψ·f₀))| H ^ N ≤ C M_{N+A}(v) ρ^{N+2A}`.

## Main definitions

* `TauCeti.WeilData.IsShortPair`: the short pairs at `(g, h)` for `ℓ` and `Ψ`.

## Main results

* `TauCeti.WeilData.exists_norm_apply_pairWeilRep_le_of_isShortPair`: the estimate along one short
  pair, `‖ℓ(ω_{a,b}(g, h) (v ⊗ Ψ·f₀))‖ ≤ C ‖ℓ ∘ ω_{a,b}(g, h)‖ |t|^l M_l(v)`.
* `TauCeti.WeilData.exists_norm_apply_pairWeilRep_mul_pow_le`: the abstract decay estimate
  `‖ℓ(ω_{a,b}(g, h) (v ⊗ Ψ·f₀))‖ H^N ≤ C M_{N+A}(v) ρ^{N+2A}`.

## Attribution

Ported from `New.IsShortPair`, `New.exists_norm_schrodingerOp_le_of_isShortPair` and
`New.exists_norm_pairWeil_schrodingerOp_mul_pow_le` (with the steps
`New.IsShortPair.invariant_span`, `New.Space.mem_adelicPoints_span_col_iff`,
`norm_le_fockMoment_toReal` and `norm_apply_le_of_large_bound`) in
`src/Lib/Weil/DualPair/KernelDecay.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the short pair is a pair of matrices; here
the vectors are families, and the mean is taken for the Haar probability on `Z(𝔸) / Z(E)`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### Short pairs -/

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- A **short pair** at `(g, h) ∈ G(s) × G(s′)` for a bounded linear form `ℓ` on the space of data
of `Hom(S, T)` and a function `Ψ` on finite adelic `n′ × n` maps, of size `(x, y, t)`: rational
vectors `d_i ∈ E^{n′}` and `c_j ∈ E^n` such that

* each `d_i` lies in the lattice of `T · h` with length at most `x`;
* each `c_j` lies in the lattice of `S · g` with length at most `y`;
* `x y ≤ t`;
* the `d_i` are pairwise orthogonal for the form of `T`, or the `c_j` for that of `S`;
* `ℓ` is invariant under the Heisenberg operators `ϱ(x⁻¹ γ)` of `Hom(S, T)` of the maps
  `γ = ∑_j z_j ⟨c_j, ·⟩_S`, `z_j ∈ E^{n′}`;
* either `d′* u c′ ≠ 0` whenever `Ψ(u) ≠ 0`, where `d′` and `c′` are the matrices with columns the
  finite coordinates `(x_T h)_f⁻¹ d_i` and `(x_S g)_f⁻¹ c_j` (`u` read as an `n′ × n` matrix), or
  the mean `∫ ℓ(ϱ(x⁻¹ a) f) da` over `Z(𝔸) / Z(E)` vanishes for every `f`, where `Z` is the span of
  the rank-one maps `d_i ⟨c_j, ·⟩_S` and `da` is the Haar probability. -/
structure IsShortPair (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (ℓ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ) {p q : Type*}
    [Fintype q] (d : p → n' → E) (c : q → n → E) (x y t : ℝ) : Prop where
  /-- The `d_i` are lattice vectors of `T · h`. -/
  mem_lattice_target : ∀ i, d i ∈ (MulOpposite.op h • T).lattice
  /-- The `d_i` have length at most `x` in `T · h`. -/
  vectorLength_target_le : ∀ i, (MulOpposite.op h • T).vectorLength (d i) ≤ x
  /-- The `c_j` are lattice vectors of `S · g`. -/
  mem_lattice_source : ∀ j, c j ∈ (MulOpposite.op g • S).lattice
  /-- The `c_j` have length at most `y` in `S · g`. -/
  vectorLength_source_le : ∀ j, (MulOpposite.op g • S).vectorLength (c j) ≤ y
  /-- The product of the two length bounds is at most `t`. -/
  mul_le : x * y ≤ t
  /-- The `d_i`, or the `c_j`, are pairwise orthogonal. -/
  isotropic : (∀ i i', T.gramForm (d i) (d i') = 0) ∨ ∀ j j', S.gramForm (c j) (c j') = 0
  /-- `ℓ` is invariant under the Heisenberg operators of the maps `∑_j z_j ⟨c_j, ·⟩_S`. -/
  invariant : ∀ (z : q → n' → E) (f : W.spaceOfData (pairSigns s' s)),
    ℓ (W.dataHeisenbergRep (pairSigns s' s)
      ((S.hom T).rationalVectors (∑ j, S.rankOneMap (z j) (c j))) f) = ℓ f
  /-- Either `d′* u c′ ≠ 0` whenever `Ψ(u) ≠ 0`, or the mean of `ℓ ∘ ϱ` over the adelic points of
  the span `Z` of the rank-one maps `d_i ⟨c_j, ·⟩_S` vanishes, for the Haar probability on the
  compact group `Z(𝔸) / Z(E)` with its Borel σ-algebra. -/
  support_or_mean_eq_zero : (∀ u, Ψ u ≠ 0 →
    (of fun k i ↦ ((MulOpposite.op h • T).rationalVectors (d i)).2 k)ᴴ * of (Function.curry u) *
      of (fun l j ↦ ((MulOpposite.op g • S).rationalVectors (c j)).2 l) ≠ 0) ∨
    letI Z := Submodule.span E (Set.range fun ij : p × q ↦ S.rankOneMap (d ij.1) (c ij.2))
    letI : MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints) := borel _
    haveI : BorelSpace (Z.adelicPoints ⧸ Z.rationalPoints) := ⟨rfl⟩
    ∀ f, ∫ a : Z.adelicPoints ⧸ Z.rationalPoints, ℓ (W.dataHeisenbergRep (pairSigns s' s)
      ((S.hom T).frameCoords.symm (Quotient.out a : Z.adelicPoints)) f) ∂Measure.addHaarMeasure ⊤ =
        0

variable {W} in
/-- Along a short pair, `ℓ` is invariant under the Heisenberg operators of `Hom(S, T)` of all the
vectors `γ` of the span of the rank-one maps `d_i ⟨c_j, ·⟩_S`. -/
theorem IsShortPair.apply_dataHeisenbergRep_of_mem_span {S : FramedHermitianSpace E s}
    {T : FramedHermitianSpace E s'} {g : adelicUnitaryGroup E s} {h : adelicUnitaryGroup E s'}
    {ℓ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} {p q : Type*}
    [Finite p] [Fintype q] {d : p → n' → E} {c : q → n → E} {x y t : ℝ}
    (h_pair : W.IsShortPair S T g h ℓ Ψ d c x y t) {γ : n' × n → E}
    (hγ : γ ∈ Submodule.span E (Set.range fun ij : p × q ↦ S.rankOneMap (d ij.1) (c ij.2)))
    (f : W.spaceOfData (pairSigns s' s)) :
    ℓ (W.dataHeisenbergRep (pairSigns s' s) ((S.hom T).rationalVectors γ) f) = ℓ f := by
  -- `∑_{ij} r_{ij} d_i ⟨c_j, ·⟩_S = ∑_j (∑_i r_{ij} d_i) ⟨c_j, ·⟩_S`.
  have := Fintype.ofFinite p
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hγ
  have h_sum : ∑ ij, r ij • S.rankOneMap (d ij.1) (c ij.2) =
      ∑ j, S.rankOneMap (∑ i, r (i, j) • d i) (c j) := by
    simp only [← FramedHermitianSpace.sum_rankOneMap_left,
      ← FramedHermitianSpace.rankOneMap_smul_left, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [h_sum]
  exact h_pair.invariant _ f

variable [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (a b : normOneAutomorphicCharacters E)
  {P : Set (HeightOneSpectrum (𝓞 E))}

omit [DecidableEq (InfinitePlace E)] in
/-- Under the support condition of a short pair, a form `A` invariant under the Heisenberg
operators of `Hom(S, T)` of the adelic points of the span `Z` of the rank-one maps
`d_i ⟨c_j, ·⟩_S` kills `ω(x ↦ h x g⁻¹) (Ψ·f)`. -/
private theorem apply_dataWeilRep_schrodingerOp_eq_zero
    (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ) {S : FramedHermitianSpace E s}
    {T : FramedHermitianSpace E s'} {g : adelicUnitaryGroup E s} {h : adelicUnitaryGroup E s'}
    {p q : Type*} {d : p → n' → E} {c : q → n → E}
    {A : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hA : ∀ a ∈ (Submodule.span E
        (Set.range fun ij : p × q ↦ S.rankOneMap (d ij.1) (c ij.2))).adelicPoints, ∀ f,
      A (W.dataHeisenbergRep (pairSigns s' s) ((S.hom T).frameCoords.symm a) f) = A f)
    (h_supp : ∀ u, Ψ u ≠ 0 →
      (of fun k i ↦ ((MulOpposite.op h • T).rationalVectors (d i)).2 k)ᴴ * of (Function.curry u) *
        of (fun l j ↦ ((MulOpposite.op g • S).rationalVectors (c j)).2 l) ≠ 0)
    (f : W.spaceOfData (pairSigns s' s)) :
    A (W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' (g, h))
      (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f)) =
        0 := by
  classical
  set k := adelicUnitaryGroup.onHom E s s' (g, h)
  set V := S.hom T
  set z : p × q → n' × n → E := fun ij ↦ S.rankOneMap (d ij.1) (c ij.2) with hz_def
  set Z : Submodule E (n' × n → E) := Submodule.span E (Set.range z)
  -- The coordinates `(x k)⁻¹ a` of the adelic points `a` of `Z`, as an `𝔸`-linear map.
  let L : (n' × n → 𝔸[E]) →ₗ[𝔸[E]] (n' × n → 𝔸[E]) :=
    { toFun w := adelicVectorEquiv (𝓞 E) E _ ((MulOpposite.op k • V).frameCoords.symm w)
      map_add' w w' := by simp only [map_add]
      map_smul' r w := by
        funext i
        refine Prod.ext ?_ ?_ <;>
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, AdeleRing.fst_mul,
            AdeleRing.snd_mul, adelicVectorEquiv_apply, FramedHermitianSpace.frameCoords_symm_apply,
            mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _ }
  -- `A ∘ ω(k)` is invariant under the images under `L` of the adelic points of `Z`, and every
  -- point of the support of `Ψ` pairs nontrivially with one of them.
  refine W.map_schrodingerOp_eq_zero_of_support_not_orthogonal hc hΨ (Z.adelicPoints.map L)
    (A := (A ∘L W.dataWeilRep (pairSigns s' s) h₄ h₇ k).toLinearMap) ?_ ?_ _
  · rintro _ ⟨w, hw, rfl⟩ f
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, L, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousAddEquiv.symm_apply_apply,
      FramedHermitianSpace.dataWeilRep_dataHeisenbergRep_frameCoords_smul_symm]
    exact hA w hw _
  · intro u hu
    obtain ⟨i, j, hij⟩ : ∃ i j, ((of fun k i ↦ ((MulOpposite.op h • T).rationalVectors
        (d i)).2 k)ᴴ * of (Function.curry u) * of (fun l j ↦
          ((MulOpposite.op g • S).rationalVectors (c j)).2 l)) i j ≠ 0 := by
      by_contra! h_all
      exact h_supp u hu (Matrix.ext h_all)
    -- The finite coordinates of `d_i ⟨c_j, ·⟩` at `(g, h)` are `d′_{k i} conj(c′_{l j})`.
    have h_fin : ((MulOpposite.op k • V).frameCoords.symm
        (algebraMap E 𝔸[E] ∘ z (i, j))).2 = fun p ↦
          ((MulOpposite.op h • T).rationalVectors (d i)).2 p.1 *
            star (((MulOpposite.op g • S).rationalVectors (c j)).2 p.2) := by
      rw [← FramedHermitianSpace.rationalVectors_eq_frameCoords_symm, S.smul_onHom_hom T (g, h)]
      simp only [hz_def]
      rw [← FramedHermitianSpace.rankOneMap_smul,
        FramedHermitianSpace.rationalVectors_hom_rankOneMap_snd]
    have h_L : (fun k ↦ (L (algebraMap E 𝔸[E] ∘ z (i, j)) k).2) =
        ((MulOpposite.op k • V).frameCoords.symm (algebraMap E 𝔸[E] ∘ z (i, j))).2 := by
      funext p
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, adelicVectorEquiv_apply]
    have h_mem : algebraMap E 𝔸[E] ∘ z (i, j) ∈ Z.adelicPoints :=
      Submodule.algebraMap_comp_mem_adelicPoints (Submodule.subset_span ⟨(i, j), rfl⟩)
    refine ⟨L (algebraMap E 𝔸[E] ∘ z (i, j)), Submodule.mem_map_of_mem h_mem, ?_⟩
    rw [h_L, h_fin]
    convert hij using 1
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul', star_star,
      Matrix.mul_apply, conjTranspose_apply, of_apply, Function.curry, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The estimate along a short pair.** Let `P` be disjoint from its conjugate, `Ψ`
Schwartz–Bruhat above `P` on finite adelic `n′ × n` maps, `f₀` in the finite part of the space of
data of `Hom(S, T)`, `l ∈ ℕ` and `p`, `q` finite. There is `C ≥ 0` such that for all spaces `S`,
`T` of signs `s`, `s′`, every short pair `d`, `c` at `(g, h)` for `ℓ` and `Ψ` of size `(x, y, t)`
(`TauCeti.WeilData.IsShortPair`) and every Fock vector `v` of finite moment `M_l(v)`,
`‖ℓ(ω_{a,b}(g, h) (v ⊗ Ψ·f₀))‖ ≤ C ‖ℓ ∘ ω_{a,b}(g, h)‖ |t|^l M_l(v)`. -/
theorem exists_norm_apply_pairWeilRep_le_of_isShortPair
    (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    {f₀ : W.spaceOfData (pairSigns s' s)} (hf₀ : f₀ ∈ W.finitePart (pairSigns s' s)) (l : ℕ)
    (p q : Type*) [Finite p] [Fintype q] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
      (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
      (ℓ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (d : p → n' → E) (c : q → n → E) (x y t : ℝ),
      W.IsShortPair S T g h ℓ Ψ d c x y t →
      ∀ v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)),
        Fock.moment l v ≠ ⊤ →
        ‖ℓ (W.pairWeilRep s s' a b h₄ h₇ (g, h) (W.realIntegrated (pairSigns s' s) v
            (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
              f₀)))‖ ≤
          C * ‖ℓ ∘L (W.pairWeilRep s s' a b h₄ h₇).toContRepresentation (g, h)‖ * |t| ^ l *
            (Fock.moment l v).toReal := by
  classical
  have := Fintype.ofFinite p
  set Ψ' : LinearMap.range (W.schrodingerCombination (n := n' × n) P) :=
    ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
  obtain ⟨C, hC, h_approx⟩ := FramedHermitianSpace.exists_norm_sub_subspaceMean_apply_le W h₄ h₇
    (W.schrodingerOp_mem_finitePart hc Ψ' hf₀) l (p × q)
  refine ⟨C, hC, fun S T g h ℓ d c x y t h_pair v hv ↦ ?_⟩
  -- The rank-one maps `d_i ⟨c_j, ·⟩` in `V = Hom(S, T)`, moved by `k = (x ↦ h x g⁻¹)`, are
  -- lattice vectors of length at most `|t|` spanning an isotropic subspace `Z`.
  set k := adelicUnitaryGroup.onHom E s s' (g, h)
  set V := S.hom T
  set z : p × q → n' × n → E := fun ij ↦ S.rankOneMap (d ij.1) (c ij.2) with hz_def
  set Z : Submodule E (n' × n → E) := Submodule.span E (Set.range z)
  have hz_mem (ij : p × q) : z ij ∈ (MulOpposite.op k • V).lattice := by
    simp only [hz_def]
    rw [S.smul_onHom_hom T (g, h), ← FramedHermitianSpace.rankOneMap_smul]
    exact FramedHermitianSpace.rankOneMap_mem_lattice _ _ (h_pair.mem_lattice_target ij.1)
      (h_pair.mem_lattice_source ij.2)
  have hz_len (ij : p × q) : (MulOpposite.op k • V).vectorLength (z ij) ≤ |t| := by
    simp only [hz_def]
    rw [S.smul_onHom_hom T (g, h), ← FramedHermitianSpace.rankOneMap_smul]
    refine (FramedHermitianSpace.vectorLength_hom_rankOneMap_le _ _ _ _).trans ?_
    refine (mul_le_mul (h_pair.vectorLength_target_le ij.1) (h_pair.vectorLength_source_le ij.2)
      (FramedHermitianSpace.vectorLength_nonneg _ _) ?_).trans (h_pair.mul_le.trans (le_abs_self t))
    exact (FramedHermitianSpace.vectorLength_nonneg _ _).trans (h_pair.vectorLength_target_le ij.1)
  have hZ : ∀ γ ∈ Z, ∀ η ∈ Z, V.gramForm γ η = 0 := fun _ hγ _ hη ↦
    S.gramForm_hom_eq_zero_of_mem_span_rankOneMap T h_pair.isotropic hγ hη
  -- `Λ = a(det h) b(det g)⁻¹ ℓ` is invariant under the rational points of `Z`.
  set Λ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ := (pairCharacter s s' a b (g, h) : ℂ) • ℓ
  have hΛ : ∀ γ ∈ Z, ∀ f,
      Λ (W.dataHeisenbergRep (pairSigns s' s) (V.rationalVectors γ) f) = Λ f := fun γ hγ f ↦ by
    rw [_root_.smul_apply, _root_.smul_apply, h_pair.apply_dataHeisenbergRep_of_mem_span hγ]
  have hΛω : Λ ∘L W.dataWeilRep (pairSigns s' s) h₄ h₇ k =
      ℓ ∘L (W.pairWeilRep s s' a b h₄ h₇).toContRepresentation (g, h) := by
    ext f
    simp [Λ, k, pairWeilRep_apply]
  -- The Haar probability on the compact group `Z(𝔸) / Z(E)`, for the Borel σ-algebra (so the
  -- `BorelSpace` instance holds by definition).
  let _ : MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints) := borel _
  have : BorelSpace (Z.adelicPoints ⧸ Z.rationalPoints) := ⟨rfl⟩
  set ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self⟩
  set Λ₀ := V.subspaceMean W hZ hΛ ν
  set F := W.realIntegrated (pairSigns s' s) v (W.schrodingerOp (pairSigns s' s) hc Ψ' f₀) with hF
  -- The mean `Λ₀` vanishes at `ω(k) F`: by the support condition, as `Λ₀` is invariant under the
  -- adelic points of `Z`, or because the mean of `ℓ` vanishes and `Λ₀` is a multiple of it.
  have h_zero : Λ₀ (W.dataWeilRep (pairSigns s' s) h₄ h₇ k F) = 0 := by
    rcases h_pair.support_or_mean_eq_zero with h_supp | h_mean
    · rw [hF, W.realIntegrated_schrodingerOp hc Ψ' v f₀]
      exact apply_dataWeilRep_schrodingerOp_eq_zero W h₄ h₇ hc hΨ
        (fun a ha f ↦ V.subspaceMean_apply_dataHeisenbergRep W hZ hΛ ν ha f) h_supp _
    · -- `V` and `ν` are the space and the Haar probability for which `h_mean` is stated.
      simp only [Λ₀, FramedHermitianSpace.subspaceMean_apply, Λ, _root_.smul_apply, integral_smul]
      exact (congrArg _ (h_mean _)).trans (smul_zero _)
  -- `Z` is by definition the span of the `z_{ij}`.
  have h_bound := h_approx V k |t| z Z (abs_nonneg t) hz_mem hz_len rfl hZ Λ hΛ ν v hv
  rwa [_root_.sub_apply, h_zero, sub_zero, hΛω, ← ContinuousLinearMap.comp_apply,
    hΛω, ContinuousLinearMap.comp_apply, ContinuousRep.toContRepresentation_apply] at h_bound

/-- **The abstract decay estimate.** Let `P` be disjoint from its conjugate, `Ψ` Schwartz–Bruhat
above `P` on finite adelic `n′ × n` maps, `f₀` in the finite part of the space of data of
`Hom(S, T)`, `N, A ∈ ℕ`, `Y, Z ∈ ℝ` and `p`, `q` finite. There is `C` such that for all spaces `S`,
`T` of signs `s`, `s′`, all `g`, `h`, `ℓ`, `ρ ≥ 1`, `H > 0` and Fock vectors `v` with finite moment
`M_{N+A}(v)`: if `‖ℓ(ω_{a,b}(g, h) f)‖ ≤ Y ‖f‖ (ρ H)^A` for all `f`, and for `H > 2` there is a
short pair `d`, `c` at `(g, h)` for `ℓ` and `Ψ` of size `(x, y, Z ρ (2 / H))`, then
`‖ℓ(ω_{a,b}(g, h) (v ⊗ Ψ·f₀))‖ H^N ≤ C M_{N+A}(v) ρ^{N+2A}`. -/
theorem exists_norm_apply_pairWeilRep_mul_pow_le
    (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    {f₀ : W.spaceOfData (pairSigns s' s)} (hf₀ : f₀ ∈ W.finitePart (pairSigns s' s)) (N A : ℕ)
    (Y Z : ℝ) (p q : Type*) [Finite p] [Fintype q] :
    ∃ C : ℝ, ∀ (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
      (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
      (ℓ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (ρ H : ℝ),
      Fock.moment (N + A) v ≠ ⊤ → 1 ≤ ρ → 0 < H →
      (∀ f, ‖ℓ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f)‖ ≤ Y * ‖f‖ * (ρ * H) ^ A) →
      (2 < H → ∃ (d : p → n' → E) (c : q → n → E) (x y : ℝ),
        W.IsShortPair S T g h ℓ Ψ d c x y (Z * ρ * (2 / H))) →
      ‖ℓ (W.pairWeilRep s s' a b h₄ h₇ (g, h) (W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
            f₀)))‖ * H ^ N ≤
        C * (Fock.moment (N + A) v).toReal * ρ ^ (N + 2 * A) := by
  -- For `H > 2` the short pair gains `|Z ρ (2 / H)| ^ (N + A)` over `‖ℓ ∘ ω_{a,b}(g, h)‖`; for
  -- `H ≤ 2` the norm of `ℓ ∘ ω_{a,b}(g, h)` suffices.
  obtain ⟨C, hC, h_pair⟩ :=
    W.exists_norm_apply_pairWeilRep_le_of_isShortPair h₄ h₇ a b hc hΨ hf₀ (N + A) p q
  -- `J v = v ⊗ Ψ·f₀`.
  let J : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)) →L[ℂ]
      W.spaceOfData (pairSigns s' s) :=
    (W.realIntegrated (pairSigns s' s)).flip
      (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f₀)
  let C' : ℝ := C * |Z| ^ (N + A) + ‖J‖
  refine ⟨C' * |Y| * 2 ^ (N + A), fun S T v g h ℓ ρ H hv hρ hH h_growth h_short ↦ ?_⟩
  set L := ℓ ∘L (W.pairWeilRep s s' a b h₄ h₇).toContRepresentation (g, h)
  set m := (Fock.moment (N + A) v).toReal
  have hL : ‖L‖ ≤ |Y| * (ρ * H) ^ A :=
    L.opNorm_le_bound (by positivity) fun f ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousRep.toContRepresentation_apply]
      exact (h_growth f).trans (by grw [le_abs_self Y, mul_right_comm])
  -- `‖v‖ ≤ M_{N+A}(v)`, since `M_0(v) = ‖v‖`.
  have h_norm : ‖v‖ ≤ m := by
    rw [← toReal_eNorm, ← Fock.moment_zero]
    refine ENNReal.toReal_mono hv ?_
    simp only [Fock.moment_eq_lintegral_ofReal, pow_zero, one_mul]
    exact lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))))
  have hLJ : L (J v) = ℓ (W.pairWeilRep s s' a b h₄ h₇ (g, h) (W.realIntegrated (pairSigns s' s) v
      (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f₀))) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousRep.toContRepresentation_apply,
      ContinuousLinearMap.flip_apply]
  have h_gain : ‖L (J v)‖ ≤ C' * ‖L‖ * (ρ * (2 / H)) ^ (N + A) * m := by
    rcases lt_or_ge 2 H with hH_large | hH_small
    · obtain ⟨d, c, x, y, h_dc⟩ := h_short hH_large
      calc ‖L (J v)‖
        _ ≤ C * ‖L‖ * |Z * ρ * (2 / H)| ^ (N + A) * m := by
          rw [hLJ]
          exact h_pair S T g h ℓ d c x y _ h_dc v hv
        _ = C * |Z| ^ (N + A) * ‖L‖ * (ρ * (2 / H)) ^ (N + A) * m := by
          rw [mul_assoc Z, abs_mul, abs_of_nonneg (a := ρ * (2 / H)) (by positivity)]
          ring
        _ ≤ C' * ‖L‖ * (ρ * (2 / H)) ^ (N + A) * m := by
          gcongr
          exact le_add_of_nonneg_right (norm_nonneg J)
    · have h_one : 1 ≤ (ρ * (2 / H)) ^ (N + A) :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le hρ ((one_le_div hH).2 hH_small))
      calc ‖L (J v)‖
        _ ≤ ‖J‖ * ‖L‖ * 1 * ‖v‖ := by
          grw [L.le_opNorm, J.le_opNorm, mul_one, mul_comm ‖J‖ ‖L‖, mul_assoc]
        _ ≤ C' * ‖L‖ * (ρ * (2 / H)) ^ (N + A) * m := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
  rw [← hLJ]
  calc ‖L (J v)‖ * H ^ N
    _ ≤ C' * (|Y| * (ρ * H) ^ A) * (ρ * (2 / H)) ^ (N + A) * m * H ^ N := by grw [h_gain, hL]
    _ = C' * |Y| * 2 ^ (N + A) * m * ρ ^ (N + 2 * A) := by
      simp [mul_pow, div_pow, pow_add, two_mul, field]

end WeilData

end TauCeti
