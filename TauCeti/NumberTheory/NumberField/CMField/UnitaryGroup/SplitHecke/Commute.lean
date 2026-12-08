/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.DisjointPlaces
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RepresentationTheory.HeckeAlgebra.Level
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Commutation laws of the split Hecke operators

Let `w` be a split finite place of a CM field `E` and `T_{w,j}` the Hecke operators
(`Representation.splitHeckeOperator`) of a representation `ρ` of the finite adelic unitary group
`G_f`. On vectors `v` spherical at `w`:

* `T_{w,j}` commutes with `ρ g` for every `g ∈ G_f` whose component at `w` lies in `GL_n(𝒪_w)`;
* consequently `T_{w,j}` preserves the vectors on which a subgroup `K ⊆ K₀` acts through a
  character `χ`;
* `T_{w,i} T_{u,j} v = T_{u,j} T_{w,i} v` for every split place `u ≠ conj w`. For `u = w` this is
  the commutativity of the spherical Hecke operators of `GL_n(E_w)` (Gelfand's trick); for `u`
  outside `{w, conj w}` the operators commute on all of `W`
  (`Representation.commute_splitHeckeOperator_of_disjoint`).

## Main results

* `Representation.splitHeckeOperator_apply_comm_of_proj_mem`
* `Representation.splitHeckeOperator_apply_mem_weightSpace`
* `Representation.splitHeckeOperator_apply_splitHeckeOperator_apply_comm`

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), 3.3.3.

## Attribution

These statements are ported from `New.heckeSplit_comm_of_atPlace_mem`,
`New.heckeSplit_mem_levelSpace` and `New.heckeSplit_comm` in
`src/Lib/Weil/Unramified/SplitHecke.lean` of leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The case `u = conj w` of the last statement is not covered
here.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {v : W}

/-- **`T_{w,j}` commutes with elements integral at `w`.** If `v` is spherical at `w` and the
component of `g ∈ G_f` at `w` lies in `GL_n(𝒪_w)`, then `T_{w,j} (ρ g v) = ρ g (T_{w,j} v)`. -/
theorem splitHeckeOperator_apply_comm_of_proj_mem (hv : v ∈ ρ.splitSphericalVectors w hw)
    {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : proj E (Fin n) w g ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) (j : ℕ) :
    ρ.splitHeckeOperator w hw j (ρ g v) = ρ g (ρ.splitHeckeOperator w hw j v) := by
  -- `g = k * c` with `k = ι_w(g_w) ∈ K_w` and `c` trivial at `w` and `conj w`.
  set k := ofSplitPlace E (Fin n) w hw (proj E (Fin n) w g)
  set c := cut E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ
    (preimage_conjPlace_compl_pair w) g
  have hgkc : k * c = g := ofSplitPlace_proj_mul_cut_compl hw g
  have hc : c ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ :=
    cut_mem_supportedOn _ g
  have hk : k ∈ sphericalSubgroup E (Fin n) w hw :=
    (ofSplitPlace_mem_sphericalSubgroup_iff hw).2 hg
  have hfix {x : W} (hx : x ∈ ρ.splitSphericalVectors w hw) : ρ g x = ρ c x := by
    rw [← hgkc, map_mul, mul_apply_eq_comp, ← apply_ofSplitPlace_comm hw hc,
      (mem_splitSphericalVectors_iff hw).1 hx k hk]
  rw [hfix hv, hfix (splitHeckeOperator_apply_mem_splitSphericalVectors hw hv j),
    splitHeckeOperator_apply_comm hw hc]

/-- **`T_{w,j}` preserves level spaces inside `K₀`.** If `K ⊆ K₀` acts on `v` through a character
`χ` and `v` is spherical at `w`, then `K` acts on `T_{w,j} v` through `χ`. -/
theorem splitHeckeOperator_apply_mem_weightSpace (hv : v ∈ ρ.splitSphericalVectors w hw)
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hK : K ≤ integralAdelicUnitaryGroup E (Fin n))
    {χ : K →* A} (hvK : v ∈ weightSpace (ρ.comp K.subtype) χ) (j : ℕ) :
    ρ.splitHeckeOperator w hw j v ∈ weightSpace (ρ.comp K.subtype) χ := by
  rw [mem_weightSpace] at hvK ⊢
  intro k
  have hk : proj E (Fin n) w k ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) :=
    (mem_integralAdelicUnitaryGroup_iff_forall_place.1 (hK k.property)) w
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hvK ⊢
  rw [← splitHeckeOperator_apply_comm_of_proj_mem hw hv hk, hvK, map_smul]

/-- **Commutation of the Hecke operators at one split place.** On a vector spherical at `w`,
`T_{w,i} T_{w,j} v = T_{w,j} T_{w,i} v`. -/
theorem splitHeckeOperator_apply_splitHeckeOperator_apply_comm_self
    (hv : v ∈ ρ.splitSphericalVectors w hw) (i j : ℕ) :
    ρ.splitHeckeOperator w hw i (ρ.splitHeckeOperator w hw j v) =
      ρ.splitHeckeOperator w hw j (ρ.splitHeckeOperator w hw i v) := by
  let O := (w.adicCompletionIntegers E : ValuationSubring (w.adicCompletion E))
  let K := integralGL O (w.adicCompletion E) (Fin n)
  have : CompactSpace (Valued.v (R := w.adicCompletion E)).valuationSubring :=
    inferInstanceAs (CompactSpace (w.adicCompletionIntegers E))
  have : IsHeckeTriple (⊤ : Submonoid (GL (Fin n) (w.adicCompletion E))) K K :=
    .top_of_isCompact_of_isOpen (Valued.isCompact_range_generalLinearGroup_map_valuationSubring _)
      (Valued.isOpen_range_generalLinearGroup_map_valuationSubring _)
  have hvK := (mem_splitSphericalVectors_iff_mem_weightSpace hw).1 hv
  -- On `K`-fixed vectors, composing two Hecke operators is the operator of the convolution.
  have hcomp {f f' : GL (Fin n) (w.adicCompletion E) → A} (hf : K.IsHeckeFunction f)
      (hf' : K.IsHeckeFunction f') :
      heckeOperator (ρ.comp (ofSplitPlace E (Fin n) w hw)) K f'
          (heckeOperator (ρ.comp (ofSplitPlace E (Fin n) w hw)) K f v) =
        heckeOperator (ρ.comp (ofSplitPlace E (Fin n) w hw)) K (K.heckeConv f' f) v := by
    rw [heckeOperator_heckeOperator (fun g k hk ↦ hf.mul_right g hk) hf.finite_support hvK
      hf'.finite_support]
    refine congrArg (fun F ↦ heckeOperator (ρ.comp (ofSplitPlace E (Fin n) w hw)) K F v)
      (funext fun x ↦ ?_)
    rw [Subgroup.heckeConv_def, finsum_eq_sum_of_support_subset _ fun q hq ↦
      hf'.finite_support.mem_toFinset.2 (left_ne_zero_of_mul hq)]
    -- both finsets are `hf'.finite_support.toFinset`, up to unfolding `Function.support`
    rfl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers E)
  let π := Units.mk0 (algebraMap _ (w.adicCompletion E) ϖ)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero)
  have hi := K.isHeckeFunction_indicator_doubleCoset (A := A) (minusculeDiag π n i)
  have hj := K.isHeckeFunction_indicator_doubleCoset (A := A) (minusculeDiag π n j)
  simp only [splitHeckeOperator_eq hw ρ hϖ (π := π) rfl, doubleCosetOperator_def]
  rw [hcomp hj hi, hcomp hi hj, hi.heckeConv_comm_integralGL O hj]

/-- **Commutation of split Hecke operators away from the conjugate place.** For split places `w`
and `u` with `u ≠ conj w` and a vector `v` spherical at `w`,
`T_{w,i} T_{u,j} v = T_{u,j} T_{w,i} v`. -/
theorem splitHeckeOperator_apply_splitHeckeOperator_apply_comm {u : HeightOneSpectrum (𝓞 E)}
    (hu : u.conjPlace ≠ u) (huw : u ≠ w.conjPlace) (hv : v ∈ ρ.splitSphericalVectors w hw)
    (i j : ℕ) :
    ρ.splitHeckeOperator w hw i (ρ.splitHeckeOperator u hu j v) =
      ρ.splitHeckeOperator u hu j (ρ.splitHeckeOperator w hw i v) := by
  rcases eq_or_ne u w with rfl | huw'
  · exact splitHeckeOperator_apply_splitHeckeOperator_apply_comm_self hw hv i j
  · have h : Disjoint ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) {u, u.conjPlace} := by
      simp only [Set.disjoint_insert_left, Set.disjoint_singleton_left, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      refine ⟨⟨huw'.symm, fun h ↦ huw ?_⟩, ⟨huw.symm, fun h ↦ huw' ?_⟩⟩
      · rw [h, conjPlace_conjPlace]
      · rw [← conjPlace_conjPlace u, ← h, conjPlace_conjPlace]
    exact LinearMap.congr_fun (commute_splitHeckeOperator_of_disjoint ρ hw hu h i j).eq v

end Representation
