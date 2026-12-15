/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.WeilOperators
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.Cocycle
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteRestriction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# The adelic Weil representation

Let `E` be a CM field with a CM type `Φ` and Weil data `(j, α, υ)`, containing a primitive fourth
and a primitive seventh root of unity, and let `s` be signs on a finite set `ι`. The adelic unitary
group `G(s) = G_∞(s) × G_f` acts on `𝔸^ι` with the adelic multiplier `Δ`, whose cocycle on the
adelic vacuum is the finite cocycle `c_f` (`TauCeti.WeilData.adelicMultiplier_cocycle_eq`), and
`c_f = 1` (`TauCeti.WeilData.unitaryFinMultiplier_cocycle_eq_one`). So the Weil operators of `Δ`
on the space of data `𝒮(V)` form a representation `ω_V` of `G(s)`
(`TauCeti.WeilData.dataWeilRep`).

It is jointly continuous, preserves `⟨·, ·⟩`, intertwines `ϱ(x)` with `ϱ(g x)`, has vacuum
coefficient `⟨vac, ω_V(g) vac⟩ = (conj Δ(g))⁻¹`, and satisfies
`‖ω_V(g)‖ ≤ ‖vac‖ · |Δ(g)| ≤ ‖vac‖ · ∏_w ‖Φ_w g_w‖^{|ι|} · [Ô^ι : Ô^ι ∩ g_f⁻¹Ô^ι]^{1/2}`. Bounded
maps out of `𝒮(V)` are determined by their values on the vectors `ω_V(g) ϱ(y) vac` for one `g`.
Along the orthogonal sum of the Fock datum of the real coordinates and the finite datum, `ω_V(g)`
is the tensor product of the Fock Weil operator of `(Φ_w g_w)_w` and of `ω_V(g_f)`:
`ω_V(g)(v ⊗ f) = ω(g_∞) v ⊗ ω_V(g_f) f`, and on external products of Fock vectors `ω(g_∞)` acts
place by place.

## Main definitions

* `TauCeti.WeilData.dataWeilRep`: the adelic Weil representation `ω_V` of `G(s)` on `𝒮(V)`.

## Main results

* `TauCeti.WeilData.adelicMultiplier_cocycle_eq_one`: the cocycle of `Δ` on the adelic vacuum is
  trivial.
* `TauCeti.WeilData.continuous_dataWeilRep`, `TauCeti.WeilData.innerSL_dataWeilRep`,
  `TauCeti.WeilData.dataWeilRep_dataHeisenbergRep`,
  `TauCeti.WeilData.innerSL_dataVacuum_dataWeilRep_dataVacuum`,
  `TauCeti.WeilData.norm_dataWeilRep_le`, `TauCeti.WeilData.norm_dataWeilRep_le_prod`: the laws of
  `ω_V`.
* `TauCeti.WeilData.dataWeilRep_finHeisenbergOp`: `ω_V(g) ϱ_f(z) = ϱ_f(g_f z) ω_V(g)` for the
  finite Heisenberg operators `ϱ_f`.
* `TauCeti.WeilData.hom_ext_dataWeilRep`: two bounded maps out of `𝒮(V)` that agree on all
  `ω_V(g) ϱ(y) vac` are equal.
* `TauCeti.WeilData.dataWeilRep_realIntegrated`,
  `TauCeti.WeilData.dataWeilRep_realIntegrated_piTensor`: `ω_V(g)(v ⊗ f) = ω(g_∞) v ⊗ ω_V(g_f) f`,
  and its form on external products of Fock vectors over the infinite places;
  `TauCeti.WeilData.dataWeilRep_ofFinite_realIntegrated`: `ω_V(g)(v ⊗ f) = v ⊗ ω_V(g) f` for
  `g ∈ G_f`.

## References

* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994).
* M. Harris, S. S. Kudla and W. J. Sweet, *Theta dichotomy for unitary groups*, J. Amer. Math. Soc.
  9 (1996).

## Attribution

Ported from `New.adelicAction`, `New.Space.ω`, `New.Space.continuous_omega`,
`New.Space.omega_rho`, `New.Space.dataInner_omega`, `New.Space.dataInner_vacElem_omega_vacElem`,
`New.Space.norm_omega_le` and `New.Space.ext_of_vacElem` in
`src/Lib/Weil/Construction/AdelicRepresentation.lean`, and from `New.Space.omega_integrated` and
`New.Space.omega_finHeisenbergOp` in `src/Lib/Weil/Construction/VacuumProjections.lean`, of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the roots of unity come from a
primitive `5040`-th root of unity assumed of `E`; here they are hypotheses. The tensor
factorisation is proved here on the pure tensors of the orthogonal sum, through
`TauCeti.HeisenbergDatum.OrthogonalSum.weilRep_tmul`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ} {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include h₄ h₇

/-- **The cocycle of the adelic multiplier is trivial**: for `E` containing a primitive fourth and
a primitive seventh root of unity, the cocycle of `Δ` on the adelic vacuum is `1`. -/
theorem adelicMultiplier_cocycle_eq_one (g h : adelicUnitaryGroup E s) :
    (W.adelicMultiplier s).cocycle (W.adelicVacuum ι) g h = 1 := by
  classical
  rw [adelicMultiplier_cocycle_eq, W.unitaryFinMultiplier_cocycle_eq_one h₄ h₇]

variable (s) in
/-- The **adelic Weil representation** `ω_V` of `G(s)` on the space of data `𝒮(V)`:
`ω_V(g) f = Δ(g) · ∫ f(y) · ϱ(g y) vac dμ(y)`, the Weil representation of the adelic multiplier
`Δ`, whose cocycle is trivial. -/
def dataWeilRep : adelicUnitaryGroup E s →* W.spaceOfData s →L[ℂ] W.spaceOfData s :=
  weilRep (W.adelicVacuum ι) (W.adelicMultiplier s) (W.adelicMultiplier_cocycle_eq_one h₄ h₇)

/-- `ω_V` is the Weil representation of the adelic multiplier: `dataWeilRep` is defined to be
it. -/
theorem dataWeilRep_eq :
    W.dataWeilRep s h₄ h₇ =
      weilRep (W.adelicVacuum ι) (W.adelicMultiplier s) (W.adelicMultiplier_cocycle_eq_one h₄ h₇) :=
  (rfl)

/-! ### The laws of `ω_V` -/

/-- **`ω_V` is jointly continuous**: `(g, f) ↦ ω_V(g) f` is continuous on `G(s) × 𝒮(V)`. -/
theorem continuous_dataWeilRep :
    Continuous fun p : adelicUnitaryGroup E s × W.spaceOfData s ↦
      W.dataWeilRep s h₄ h₇ p.1 p.2 := by
  rw [dataWeilRep_eq]
  exact continuous_weilRep ..

/-- **`ω_V` preserves the inner product**: `⟨ω_V(g) f, ω_V(g) f'⟩ = ⟨f, f'⟩`. -/
@[simp]
theorem innerSL_dataWeilRep (g : adelicUnitaryGroup E s) (f f' : W.spaceOfData s) :
    innerSL (W.dataWeilRep s h₄ h₇ g f) (W.dataWeilRep s h₄ h₇ g f') = innerSL f f' := by
  rw [dataWeilRep_eq]
  exact innerSL_weilRep ..

/-- **`ω_V` intertwines the Heisenberg operators**: `ω_V(g) ϱ(x) f = ϱ(g x) ω_V(g) f`. -/
theorem dataWeilRep_dataHeisenbergRep (g : adelicUnitaryGroup E s)
    (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s x f) =
      W.dataHeisenbergRep s (g • x) (W.dataWeilRep s h₄ h₇ g f) := by
  rw [dataHeisenbergRep_eq, dataWeilRep_eq]
  exact weilRep_heisenbergRep ..

/-- **`ω_V` moves the finite Heisenberg operators**: `ω_V(g) ϱ_f(z) f = ϱ_f(g_f z) ω_V(g) f`. -/
theorem dataWeilRep_finHeisenbergOp (g : adelicUnitaryGroup E s) (z : ι → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.finHeisenbergOp s z f) =
      W.finHeisenbergOp s (adelicUnitaryGroup.finitePart E s g • z)
        (W.dataWeilRep s h₄ h₇ g f) := by
  classical
  have h : g • W.finVec z = W.finVec (adelicUnitaryGroup.finitePart E s g • z) := by
    rw [finVec_eq_coordEquiv, finVec_eq_coordEquiv, smul_coordEquiv, smul_zero]
  rw [finHeisenbergOp_apply, finHeisenbergOp_apply, map_smul, dataWeilRep_dataHeisenbergRep, h,
    semichar_unitary_smul]

/-- `ω_V(g) ω_V(g⁻¹) f = f`. -/
@[simp]
theorem dataWeilRep_dataWeilRep_inv (g : adelicUnitaryGroup E s) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.dataWeilRep s h₄ h₇ g⁻¹ f) = f := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- **The vacuum coefficient of `ω_V`**: `⟨vac, ω_V(g) vac⟩ = (conj Δ(g))⁻¹`. -/
theorem innerSL_dataVacuum_dataWeilRep_dataVacuum (g : adelicUnitaryGroup E s) :
    innerSL (W.dataVacuum s) (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      (conj (W.weilMultiplier g))⁻¹ := by
  rw [innerSL_dataVacuum, dataVacuum_eq, ← adelicMultiplier_apply, dataWeilRep_eq]
  exact eq_inv_of_mul_eq_one_right (conj_mul_weilRep_vacuum_apply_zero ..)

/-- **The norm bound for `ω_V`**: `‖ω_V(g)‖ ≤ ‖vac‖ · |Δ(g)|`. -/
theorem norm_dataWeilRep_le (g : adelicUnitaryGroup E s) :
    ‖W.dataWeilRep s h₄ h₇ g‖ ≤ ‖W.dataVacuum s‖ * ‖W.weilMultiplier g‖ := by
  rw [dataWeilRep_eq, dataVacuum_eq, ← adelicMultiplier_apply]
  exact norm_weilRep_le ..

open scoped Matrix.Norms.L2Operator in
/-- **The explicit norm bound for `ω_V`**:
`‖ω_V(g)‖ ≤ ‖vac‖ · ∏_w ‖Φ_w g_w‖^{|ι|} · [Ô^ι : Ô^ι ∩ g_f⁻¹ Ô^ι]^{1/2}`, with `‖Φ_w g_w‖` the
operator norm for the standard hermitian norm on `ℂ^ι`. -/
theorem norm_dataWeilRep_le_prod (g : adelicUnitaryGroup E s) :
    ‖W.dataWeilRep s h₄ h₇ g‖ ≤ ‖W.dataVacuum s‖ *
      ((∏ w : InfinitePlace E, ‖((Φ.unitaryAt w s (adelicUnitaryGroup.infinitePart E s g) :
        GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card ι) *
        √(finiteAdelicUnitaryGroup.relIndexLattice (adelicUnitaryGroup.finitePart E s g))) :=
  (W.norm_dataWeilRep_le h₄ h₇ g).trans
    (mul_le_mul_of_nonneg_left (W.norm_weilMultiplier_le g) (norm_nonneg _))

/-! ### Uniqueness on moved translates of the vacuum -/

/-- **Bounded maps are determined on the moved translates of the vacuum**: two bounded maps out
of `𝒮(V)` that agree on `ω_V(g) ϱ(y) vac` for one `g ∈ G(s)` and all `y ∈ 𝔸^ι` are equal. -/
theorem hom_ext_dataWeilRep {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {L L' : W.spaceOfData s →L[ℂ] X} (g : adelicUnitaryGroup E s)
    (h : ∀ y, L (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s y (W.dataVacuum s))) =
      L' (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s y (W.dataVacuum s)))) :
    L = L' :=
  hom_ext_weilRep _ g _ <| by
    simpa only [dataWeilRep_eq, dataHeisenbergRep_eq, dataVacuum_eq] using h

/-! ### The tensor factorisation -/

section Tensor

variable [DecidableEq (InfinitePlace E)]

/-- **`ω_V` on pure tensors**: along the orthogonal sum of the Fock datum of the real coordinates
and the finite datum, `ω_V(g)(a ⊗ b) = ω((Φ_w g_w)_w) a ⊗ ω_f(g_f) b`, for the Fock Weil operator
of the block diagonal element `(Φ_w g_w)_w` and the Weil operator of the finite multiplier. -/
theorem dataWeilRep_tmul (g : adelicUnitaryGroup E s)
    (a : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s))
    (b : ReproducingModel (W.finiteDatum ι) (finiteVectorMeasure (𝓞 E) E ι) (W.finiteVacuum ι)) :
    W.dataWeilRep s h₄ h₇ g ((W.adelicOrthogonalSum s).tmul (W.vacuumMeasure ι) a b) =
      (W.adelicOrthogonalSum s).tmul (W.vacuumMeasure ι)
        (Fock.weilRep _ (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)) a)
        (weilRep (W.finiteVacuum ι) (W.unitaryFinMultiplier ι)
          (W.unitaryFinMultiplier_cocycle_eq_one h₄ h₇) (adelicUnitaryGroup.finitePart E s g)
          b) := by
  rw [dataWeilRep_eq]
  exact (W.adelicOrthogonalSum s).weilRep_tmul a b (W.adelicMultiplier s) (Fock.multiplier _)
    (W.unitaryFinMultiplier ι) _ _ _
    (by rw [adelicMultiplier_apply]; exact W.weilMultiplier_eq_mul g)
    (fun x ↦ by rw [adelicOrthogonalSum_equiv]; exact W.smul_coordEquiv g x)

/-- **The tensor factorisation of `ω_V`**: `ω_V(g)(v ⊗ f) = ω(g_∞) v ⊗ ω_V(g_f) f`, where `⊗` is
the real insertion, `ω(g_∞)` is the Fock Weil operator of the block diagonal element
`(Φ_w g_w)_w`, and `g_f` acts as `(1, g_f) ∈ G(s)`. -/
theorem dataWeilRep_realIntegrated (g : adelicUnitaryGroup E s)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f) =
      W.realIntegrated s
        (Fock.weilRep _ (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)) v)
        (W.dataWeilRep s h₄ h₇
          (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)) f) := by
  -- The real insertion of `v` into a pure tensor `a ⊗ b` is `a 0 • v ⊗ b`.
  have h_ins (u a : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s))
      (b : ReproducingModel (W.finiteDatum ι) (finiteVectorMeasure (𝓞 E) E ι)
        (W.finiteVacuum ι)) :
      W.realIntegrated s u ((W.adelicOrthogonalSum s).tmul (W.vacuumMeasure ι) a b) =
        a 0 • (W.adelicOrthogonalSum s).tmul (W.vacuumMeasure ι) u b := by
    rw [realIntegrated_eq_tmul, finiteRestriction_tmul, map_smul]
  -- Both sides are bounded in `f`; compare them on translates of the vacuum, which are pure
  -- tensors of translates of the two vacua.
  suffices h_comp : W.dataWeilRep s h₄ h₇ g ∘L W.realIntegrated s v =
      W.realIntegrated s
        (Fock.weilRep _ (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)) v) ∘L
        W.dataWeilRep s h₄ h₇
          (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)) from
    DFunLike.congr_fun h_comp f
  refine hom_ext ((W.adelicOrthogonalSum s).equiv.surjective.forall.mpr fun ⟨a, b⟩ ↦ ?_)
  rw [(W.adelicOrthogonalSum s).heisenbergRep_equiv_vacuum (μ₁ := Fock.measure _)
    (μ₂ := finiteVectorMeasure (𝓞 E) E ι)]
  simp only [ContinuousLinearMap.comp_apply, h_ins, map_smul, dataWeilRep_tmul,
    adelicUnitaryGroup.infinitePart_ofFinite, adelicUnitaryGroup.finitePart_ofFinite, map_one,
    one_apply_eq_self]

/-- An element of `G_f` acts on the real insertion through the second factor:
`ω_V(g) (v ⊗ f) = v ⊗ ω_V(g) f` for `g ∈ G_f`, acting as `(1, g) ∈ G(s)`. -/
theorem dataWeilRep_ofFinite_realIntegrated (g : finiteAdelicUnitaryGroup E ι)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.realIntegrated s v f) =
      W.realIntegrated s v (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f) := by
  rw [dataWeilRep_realIntegrated, adelicUnitaryGroup.infinitePart_ofFinite,
    adelicUnitaryGroup.finitePart_ofFinite, map_one, map_one, one_apply_eq_self]

/-- **The tensor factorisation of `ω_V` on external products**: for Fock vectors `v_w` at the
infinite places, `ω_V(g)((⊗_w v_w) ⊗ f) = (⊗_w ω(Φ_w g_w) v_w) ⊗ ω_V(g_f) f`, where `⊗_w` is the
external product of the Fock spaces of the signs `s`. -/
theorem dataWeilRep_realIntegrated_piTensor (g : adelicUnitaryGroup E s)
    (v : InfinitePlace E → Fock.FockSpace s) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.realIntegrated s (Fock.piTensor s (InfinitePlace E) v) f) =
      W.realIntegrated s (Fock.piTensor s (InfinitePlace E) fun w ↦
          Fock.weilRep s (fockUnitaryAt Φ w s (adelicUnitaryGroup.infinitePart E s g)) (v w))
        (W.dataWeilRep s h₄ h₇
          (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)) f) := by
  rw [dataWeilRep_realIntegrated, fockBlockUnitary_apply, Fock.weilRep_piTensor]

end Tensor

end WeilData

end TauCeti
