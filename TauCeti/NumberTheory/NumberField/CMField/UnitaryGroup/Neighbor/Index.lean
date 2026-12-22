/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Multiplier
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# One neighbour step lowers the index of the standard lattice

Let `E` be a CM field, `L = Ôⁱ` the standard lattice
(`IsDedekindDomain.FiniteAdeleRing.piIntegralAdeles`) in the finite adeles `𝔸_fⁱ`, and
`γ ∈ G_f` an element of the finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup`). The *lattice index* of `γ` is
`[L : L ∩ γ⁻¹L]`, expressed here as the relative index
(`TauCeti.finiteAdelicUnitaryGroup.relIndexLattice`) of the preimage of `L` under
`γ` in `L`. It is finite, and it is the number of elements of the quotient
`L / (L ∩ γ⁻¹L)`
(`TauCeti.finiteAdelicUnitaryGroup.natCard_quotient_comap_addSubgroupOf_eq_relIndexLattice`).

The main result is the neighbour index-drop inequality: if `z ∈ L`, if `γ z` is
a neighbour vector at a finite place `w`, and if `ρ ∈ G_f` maps the neighbour of
`γ z` into `L` (`TauCeti.finiteAdelicUnitaryGroup.MapsNeighbor`), then one
neighbour step divides the index by at least the norm `q_w` of the place:
`q_w · [L : L ∩ (ργ)⁻¹L] ≤ [L : L ∩ γ⁻¹L]`
(`TauCeti.finiteAdelicUnitaryGroup.absNorm_mul_relIndexLattice_le`). The proof
counts cosets: the `q_w` multiples of `z` by representatives of the residue
field `k_w` at `w` lie in `L ∩ (ργ)⁻¹L` and are pairwise distinct modulo
`L ∩ γ⁻¹L`. The neighbour step itself is the one of Kneser's neighbour method, as
presented by Greenberg and Voight.

## References

* M. Kneser, *Klassenzahlen definiter quadratischer Formen*, Arch. Math. 8 (1957), 241–250.
* M. Greenberg, J. Voight, *Lattice methods for algebraic modular forms on classical groups*, in
  *Computations with Modular Forms*, Contrib. Math. Comput. Sci. 6, Springer (2014), 147–179, §5.

## Attribution

Adapted from `New.SiegelWeil.q_mul_norm_finMultiplier_mul_sq_le` in
`src/Lib/SiegelWeil/NeighbourLattices.lean` of [ShortProof]
(https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026
Anthropic, PBC): the coset-counting argument, the use of residue-field
representatives and the tower law for relative indices follow that proof, with
`|Δ_f(g)|²` replaced throughout by the relative index
`[L : L ∩ g⁻¹L]`.

The lattice index's value `1` at integral points and its invariance under
multiplication by integral points on either side are the index forms of the
invariance of the multiplier under the standard level in ShortProof's
`New.SiegelWeil.finMultiplier_mul_mul_of_mem_stdLevel` and of the value at
integral points in `New.SiegelWeil.vacuumCoeff_eq_one_of_mem`, from
`src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean` of the same
source.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- The **lattice index** `[L : L ∩ g⁻¹L]` of an element `g` of the finite adelic
unitary group, where `L = Ôⁱ` is the standard lattice
(`IsDedekindDomain.FiniteAdeleRing.piIntegralAdeles`): the relative index in `L` of
the preimage of `L` under the action of `g`. -/
def relIndexLattice (g : finiteAdelicUnitaryGroup E ι) : ℕ :=
  ((FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
    (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom)).relIndex
    (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι)

/-- The lattice index of `g` is the relative index in `L` of the preimage of
`L` under `g`. -/
theorem relIndexLattice_def (g : finiteAdelicUnitaryGroup E ι) :
    relIndexLattice g =
      ((FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
        (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom)).relIndex
        (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) := by
  rfl

/-- `x` lies in the preimage of the standard lattice `L = Ôⁱ` under the matrix of `g` if and
only if `g • x ∈ L`. -/
theorem mem_comap_piIntegralAdeles_iff (g : finiteAdelicUnitaryGroup E ι) (x : ι → 𝔸ᶠ[E]) :
    x ∈ (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
        (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom) ↔
      g • x ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι := by
  rw [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, mulVecLin_apply, Subgroup.smul_def,
    Units.smul_def, smul_eq_mulVec]

/-- The lattice index of `g` is `1` exactly when `g` lies in the integral
subgroup `K₀` (`TauCeti.integralAdelicUnitaryGroup`), that is, when `g` has
integral entries, equivalently when `g` maps `L` into itself. -/
theorem relIndexLattice_eq_one_iff {g : finiteAdelicUnitaryGroup E ι} :
    relIndexLattice g = 1 ↔ g ∈ integralAdelicUnitaryGroup E ι := by
  rw [relIndexLattice_def, AddSubgroup.relIndex_eq_one]
  constructor
  · intro h
    rw [mem_integralAdelicUnitaryGroup_iff]
    intro i j
    have hs : (Pi.single j 1 : ι → 𝔸ᶠ[E]) ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι := by
      rw [FiniteAdeleRing.mem_piIntegralAdeles]
      intro k
      by_cases hk : k = j <;> simp [hk]
    simpa [Matrix.mulVec_single_one] using FiniteAdeleRing.mem_comap_piIntegralAdeles.1 (h hs) i
  · intro hg a ha
    rw [FiniteAdeleRing.mem_comap_piIntegralAdeles]
    exact (FiniteAdeleRing.forall_mulVec_mem_integralAdeles_iff
      (mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hg)).2
      (FiniteAdeleRing.mem_piIntegralAdeles.1 ha)

/-- The lattice index of the identity is `1`: the identity lies in `K₀`. -/
@[simp]
theorem relIndexLattice_one : relIndexLattice (1 : finiteAdelicUnitaryGroup E ι) = 1 :=
  relIndexLattice_eq_one_iff.2 (one_mem _)

/-- The lattice index is invariant under left multiplication by `K₀`. -/
theorem relIndexLattice_mul_left_of_mem {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ integralAdelicUnitaryGroup E ι) (g : finiteAdelicUnitaryGroup E ι) :
    relIndexLattice (k * g) = relIndexLattice g := by
  rw [relIndexLattice_def, relIndexLattice_def]
  congr 1
  ext a
  simp only [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply,
    Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
  exact SetLike.ext_iff.1 (FiniteAdeleRing.comap_piIntegralAdeles_eq_of_mem_range_integralGL
      (mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hk)) _

/-- The lattice index is invariant under right multiplication by `K₀`. -/
theorem relIndexLattice_mul_right_of_mem {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ integralAdelicUnitaryGroup E ι) (g : finiteAdelicUnitaryGroup E ι) :
    relIndexLattice (g * k) = relIndexLattice g := by
  set L := FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι
  set f := ((k : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom
  have hf : Function.Surjective f := fun x ↦
    ⟨(((k⁻¹ : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ x, by
      simp [f, Matrix.mulVec_mulVec]⟩
  have hmap : L.map f = L :=
    (congrArg (·.map f) (FiniteAdeleRing.comap_piIntegralAdeles_eq_of_mem_range_integralGL
      (mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hk))).symm.trans
      (AddSubgroup.map_comap_eq_self_of_surjective hf L)
  have hcomap : L.comap (((g * k : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) :
        Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom =
      (L.comap ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).comap f := by
    ext a
    simp [f, Matrix.mulVec_mulVec]
  rw [relIndexLattice_def, relIndexLattice_def, hcomap, AddSubgroup.relIndex_comap, hmap]

/-- The lattice index is multiplicative for `x` supported on `S` and `y` supported on `Sᶜ`. -/
theorem relIndexLattice_mul_of_mem_supportedOn_compl {S : Set (HeightOneSpectrum (𝓞 E))}
    {x y : finiteAdelicUnitaryGroup E ι} (hx : x ∈ supportedOn E ι S)
    (hy : y ∈ supportedOn E ι Sᶜ) :
    relIndexLattice (x * y) = relIndexLattice x * relIndexLattice y := by
  have h := NumberField.FiniteAdeleRing.relIndex_comap_cutGL_mul_cutGL_one_sub
    (FiniteAdeleRing.isIdempotentElem_indicatorOne S) (x : GL ι 𝔸ᶠ[E]) y
  simpa only [FiniteAdeleRing.one_sub_indicatorOne, relIndexLattice_def, Subgroup.coe_mul,
    cutGL_indicatorOne_eq_self_of_mem_supportedOn hx,
    cutGL_indicatorOne_eq_self_of_mem_supportedOn hy] using h

/-! ### Finiteness of the lattice index -/

/-- **The lattice index is finite.** For every `g ∈ G_f`, the index
`[L : L ∩ g⁻¹L]` is nonzero: the preimage of the open lattice `L` under the
continuous map `v ↦ g v` is open, and an open additive subgroup has finite
index in the compact additive subgroup `L`. -/
theorem relIndexLattice_ne_zero (g : finiteAdelicUnitaryGroup E ι) :
    relIndexLattice g ≠ 0 := by
  rw [relIndexLattice_def]
  refine AddSubgroup.relIndex_ne_zero_of_isOpen_of_isCompact
    ((FiniteAdeleRing.isOpen_piIntegralAdeles _ _ _).preimage
      (continuous_const.matrix_mulVec continuous_id)) ?_
  rw [FiniteAdeleRing.coe_piIntegralAdeles]
  exact isCompact_univ_pi fun _ ↦ FiniteAdeleRing.isCompact_integralAdeles

/-- The lattice index is positive: it is a finite index, hence nonzero
(`relIndexLattice_ne_zero`). -/
theorem relIndexLattice_pos (g : finiteAdelicUnitaryGroup E ι) :
    0 < relIndexLattice g :=
  Nat.pos_of_ne_zero (relIndexLattice_ne_zero g)

/-- The lattice index of `g` is the index in `L = Ôⁱ` of `L ∩ g⁻¹L`, read as a subgroup of `L`. -/
theorem index_comap_addSubgroupOf_eq_relIndexLattice (g : finiteAdelicUnitaryGroup E ι) :
    (((FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
      (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom)).addSubgroupOf
        (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι)).index = relIndexLattice g := by
  rw [relIndexLattice_def, AddSubgroup.relIndex]

/-- `L ∩ g⁻¹L` has finite index in `L = Ôⁱ` (`relIndexLattice_ne_zero`). -/
instance finiteIndex_comap_addSubgroupOf (g : finiteAdelicUnitaryGroup E ι) :
    (((FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
      (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom)).addSubgroupOf
        (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι)).FiniteIndex :=
  ⟨by rw [index_comap_addSubgroupOf_eq_relIndexLattice]; exact relIndexLattice_ne_zero g⟩

/-- The quotient `L / (L ∩ g⁻¹L)` of `L = Ôⁱ` has `[L : L ∩ g⁻¹L]` elements. -/
theorem natCard_quotient_comap_addSubgroupOf_eq_relIndexLattice
    (g : finiteAdelicUnitaryGroup E ι) :
    Nat.card (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι ⧸
      ((FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
        (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom)).addSubgroupOf
          (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι)) = relIndexLattice g := by
  rw [← AddSubgroup.index, index_comap_addSubgroupOf_eq_relIndexLattice]

/-! ### The neighbour index drop -/

omit [DecidableEq ι] in
/-- If a local integer `d` at `w` multiplies a neighbour vector `x` at `w` into
the standard lattice `L`, then `d` lies in the maximal ideal: its residue is
`0`. -/
private theorem residue_eq_zero_of_single_smul_mem
    {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]} (hx : w.IsNeighborVector x)
    {d : w.adicCompletion E} (hd : d ∈ w.adicCompletionIntegers E)
    (h : FiniteAdeleRing.single E w d • x ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) :
    IsLocalRing.residue (w.adicCompletionIntegers E) ⟨d, hd⟩ = 0 := by
  obtain ⟨k, hk⟩ := hx.exists_valued_eq
  have hval : Valued.v (((FiniteAdeleRing.single E w d • x) k) w) ≤ 1 :=
    (mem_adicCompletionIntegers _ _ _).1
      ((FiniteAdeleRing.mem_integralAdeles.1
        ((FiniteAdeleRing.mem_piIntegralAdeles.1 h) k)) w)
  have happly : ((FiniteAdeleRing.single E w d • x) k) w = d * x k w := by
    simp [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply]
  rw [happly, Valuation.map_mul, hk] at hval
  have hle : Valued.v d ≤ WithZero.exp (-1 : ℤ) := by
    rw [← WithZero.inv_exp, ← one_mul (WithZero.exp (1 : ℤ))⁻¹]
    exact (le_mul_inv_iff₀ WithZero.exp_pos).2 hval
  have hd1 : Valued.v d < 1 :=
    hle.trans_lt (WithZero.exp_lt_one_iff.2 (by norm_num))
  rw [IsLocalRing.residue_eq_zero_iff]
  exact (Valuation.mem_maximalIdeal_iff _ _).2 hd1

/-- If `ρ` maps the neighbour of `γ z` into `L`, then `L ∩ γ⁻¹L ⊆ L ∩ (ργ)⁻¹L`:
the neighbour condition on `γ z` transports along `ρ`. -/
private theorem comap_inf_le_of_mapsNeighbor {γ ρ : finiteAdelicUnitaryGroup E ι}
    {z : ι → 𝔸ᶠ[E]} (hz : z ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι)
    (hρ : MapsNeighbor ρ (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z)) :
    (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
        (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom) ⊓
      FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι ≤
    (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
        (((ρ * γ : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) :
          Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom ⊓
      FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι := by
  intro a ha
  obtain ⟨hγa, haL⟩ := AddSubgroup.mem_inf.1 ha
  refine AddSubgroup.mem_inf.2 ⟨?_, haL⟩
  rw [FiniteAdeleRing.mem_comap_piIntegralAdeles] at hγa ⊢
  intro i
  rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
  refine hρ.mulVec_mem_of_star_dotProduct_mem _ hγa ?_ i
  rw [Matrix.star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
    (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp γ.property) z a]
  exact TauCeti.dotProduct_mem
    (forall_star_apply_mem_integralAdeles_iff.2 (FiniteAdeleRing.mem_piIntegralAdeles.1 hz))
    (FiniteAdeleRing.mem_piIntegralAdeles.1 haL)

/-- The residue representatives `single w (σ a) • z` lie in `L ∩ (ργ)⁻¹L`:
they are integral multiples of `z`, and `ρ` maps the neighbour of `γ z` into
`L`. -/
private theorem single_smul_mem_comap_inf {w : HeightOneSpectrum (𝓞 E)}
    {γ ρ : finiteAdelicUnitaryGroup E ι} {z : ι → 𝔸ᶠ[E]}
    (hz : z ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι)
    (hρ : MapsNeighbor ρ (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z))
    (σ : IsLocalRing.ResidueField (w.adicCompletionIntegers E) → w.adicCompletionIntegers E)
    (a : IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :
    FiniteAdeleRing.single E w ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E) • z ∈
      (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
          (((ρ * γ : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) :
            Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom ⊓
        FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι := by
  have hcÔ : FiniteAdeleRing.single E w
        ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E) ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    FiniteAdeleRing.single_mem_integralAdeles w (SetLike.coe_mem (σ a))
  refine AddSubgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [FiniteAdeleRing.mem_comap_piIntegralAdeles]
    intro i
    rw [Matrix.mulVec_smul, Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
      Pi.smul_apply, smul_eq_mul]
    exact mul_mem hcÔ (hρ.mulVec_mem i)
  · rw [FiniteAdeleRing.mem_piIntegralAdeles]
    intro i
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_mem hcÔ ((FiniteAdeleRing.mem_piIntegralAdeles.1 hz) i)

/-- Two residue representatives whose difference lies in `L ∩ γ⁻¹L` have the
same residue: their difference is a multiple of the neighbour vector `γ z` by
a local integer, which forces the residue of that integer to vanish. -/
private theorem residue_eq_of_sub_mem_comap_inf {w : HeightOneSpectrum (𝓞 E)}
    {γ : finiteAdelicUnitaryGroup E ι} {z : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z))
    {σ : IsLocalRing.ResidueField (w.adicCompletionIntegers E) → w.adicCompletionIntegers E}
    (hσ : Function.RightInverse σ (IsLocalRing.residue (w.adicCompletionIntegers E)))
    {a a' : IsLocalRing.ResidueField (w.adicCompletionIntegers E)}
    (h : -(FiniteAdeleRing.single E w
          ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E) • z) +
        FiniteAdeleRing.single E w
          ((σ a' : w.adicCompletionIntegers E) : w.adicCompletion E) • z ∈
      (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
          (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom) ⊓
        FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) : a = a' := by
  set c : w.adicCompletion E := ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E)
  set c' : w.adicCompletion E := ((σ a' : w.adicCompletionIntegers E) : w.adicCompletion E)
  set A : Matrix ι ι 𝔸ᶠ[E] := ((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])
  obtain ⟨hγdiff, -⟩ := AddSubgroup.mem_inf.1 h
  have h1 : A *ᵥ (-(FiniteAdeleRing.single E w c • z) + FiniteAdeleRing.single E w c' • z) =
      FiniteAdeleRing.single E w (c' - c) • (A *ᵥ z) := by
    simp only [map_sub, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, sub_smul]
    abel
  rw [FiniteAdeleRing.mem_comap_piIntegralAdeles, h1, ← FiniteAdeleRing.mem_piIntegralAdeles]
    at hγdiff
  have hres := residue_eq_zero_of_single_smul_mem hx
    (sub_mem (SetLike.coe_mem (σ a')) (SetLike.coe_mem (σ a))) hγdiff
  have hsub : (⟨c' - c, sub_mem (SetLike.coe_mem (σ a')) (SetLike.coe_mem (σ a))⟩ :
      w.adicCompletionIntegers E) = σ a' - σ a := by
    ext
    simp [c, c']
  rw [hsub, map_sub, hσ, hσ, sub_eq_zero] at hres
  exact hres.symm

/-- **One neighbour step lowers the index.** Let `z ∈ L`, let
`γ z` be a neighbour vector at a finite place `w`, and let `ρ ∈ G_f` map the
neighbour of `γ z` into `L`. Then
`q_w · [L : L ∩ (ργ)⁻¹L] ≤ [L : L ∩ γ⁻¹L]`, where `q_w` is the absolute norm
of `w`, the order of its residue field. -/
theorem absNorm_mul_relIndexLattice_le {w : HeightOneSpectrum (𝓞 E)}
    {γ ρ : finiteAdelicUnitaryGroup E ι} {z : ι → 𝔸ᶠ[E]}
    (hz : z ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι)
    (hx : w.IsNeighborVector (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z))
    (hρ : MapsNeighbor ρ (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z)) :
    w.asIdeal.absNorm * relIndexLattice (ρ * γ) ≤ relIndexLattice γ := by
  classical
  set L := FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι
  set H : AddSubgroup (ι → 𝔸ᶠ[E]) :=
    L.comap ((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom ⊓ L with hH
  set K : AddSubgroup (ι → 𝔸ᶠ[E]) := L.comap (((ρ * γ : finiteAdelicUnitaryGroup E ι) :
    GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom ⊓ L with hK
  have hHrel : H.relIndex L = relIndexLattice γ := by
    rw [hH, AddSubgroup.inf_relIndex_right, relIndexLattice_def]
  have hKrel : K.relIndex L = relIndexLattice (ρ * γ) := by
    rw [hK, AddSubgroup.inf_relIndex_right, relIndexLattice_def]
  have h_le : H ≤ K := comap_inf_le_of_mapsNeighbor (E := E) hz hρ
  have h_tower : H.relIndex K * K.relIndex L = H.relIndex L :=
    AddSubgroup.relIndex_mul_relIndex H K L h_le inf_le_right
  have h_fin : Finite (K ⧸ H.addSubgroupOf K) :=
    Nat.finite_of_card_ne_zero (left_ne_zero_of_mul (h_tower.trans_ne (by
      rw [hHrel]; exact relIndexLattice_ne_zero γ)))
  obtain ⟨σ, hσ⟩ := (IsLocalRing.residue_surjective
    (R := w.adicCompletionIntegers E)).hasRightInverse
  have h_mem (a : IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :
      FiniteAdeleRing.single E w ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E) • z ∈
        K := single_smul_mem_comap_inf (E := E) hz hρ σ a
  let classOf (a : IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :
      K ⧸ H.addSubgroupOf K :=
    QuotientAddGroup.mk ⟨FiniteAdeleRing.single E w
      ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E) • z, h_mem a⟩
  have h_inj : Function.Injective classOf := by
    intro a a' h_eq
    exact residue_eq_of_sub_mem_comap_inf (E := E) hx hσ
      (AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 h_eq))
  have h_card : w.asIdeal.absNorm ≤ H.relIndex K := by
    rw [← w.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := E)]
    exact Nat.card_le_card_of_injective classOf h_inj
  rw [← hHrel, ← hKrel, ← h_tower]
  exact Nat.mul_le_mul_right _ h_card


end TauCeti.finiteAdelicUnitaryGroup
