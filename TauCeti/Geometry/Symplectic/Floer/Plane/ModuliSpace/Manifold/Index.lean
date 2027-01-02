/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Energy

/-!
# The index of a Floer plane

Let `p` be a PSS plane with end sign `ε = ±1`, and let `u` be a Floer plane
(`TauCeti.SmoothTwoForm.IsFloerPlane`) in a closed symplectic manifold `(M, σ)` of dimension `2n`,
whose asymptotic loop is a contractible one-periodic orbit `x` of the Hamiltonian of the end. The
asymptotic loop of every Floer plane is such an orbit
(`TauCeti.SmoothTwoForm.IsFloerPlane.mem_contractiblePeriodicSolutions`). The **index** of `u` is

`ind(u) = n + ε μ(x, κ_u)`,

where `κ_u` is the cap class of `x` swept by `u` (`TauCeti.SmoothTwoForm.IsFloerPlane.capClass`) and
`μ` is the grading of capped orbits (`TauCeti.Floer.CappedOrbit.hamiltonianGrading`). If `x` is
nondegenerate it is the Fredholm index of the linearized Floer operator at `u`, the virtual
dimension of the moduli space of Floer planes near `u`. In particular the planes of index zero on
the negative plane, which define the unit of the pair-of-pants product, sweep out caps of grading
`n`.

At another cap class `κ` of `x` the grading changes by `2 c₁(κ_u - κ)`, so the parity of the index
depends only on the orbit.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerPlane.index`: the index of a Floer plane.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFloerPlane`:

* `index_positive`, `index_negative`: the index is `n + μ(x, κ_u)` on the positive plane and
  `n - μ(x, κ_u)` on the negative plane; `cast_index` states both at once in the real numbers.
* `index_positive_eq_add_grading_add_chern`, `index_negative_eq_sub_grading_add_chern`,
  `cast_index_eq_endSign_mul_grading_add_chern`: the index read at any cap class of the orbit.
* `capClass_eq_of_index_eq`: if the first Chern number determines the classes of the period group,
  then, for a fixed PSS plane sign, the orbit and the index of a Floer plane determine its cap
  class.
* `index_eq_index`: the index does not depend on the homomorphisms on `H₂(M; ℤ)` defining the cap
  classes.
* `even_index_sub`: the parity of the index.
* `exists_unitary_frame_isFredholm_and_index_eq_index`: the index is the Fredholm index of the
  linearized Floer operator, on `W^{1,2}` and on `W^{1,q}` for `2 ≤ q < ∞`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps and the dimension of their moduli spaces.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 12.1.
-/

public section

noncomputable section

open Bundle Complex Function MeasureTheory Set Filter AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Manifold Topology ENNReal

namespace TauCeti.SmoothTwoForm.IsFloerPlane

open Floer Floer.PSSPlane

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M} {p : PSSPlane}
  (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ)
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}

variable (hu : IsFloerPlane σ p K J x.val u) (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))

/-- The **index** `n + ε μ(x, κ_u)` of a Floer plane `u` with contractible asymptotic orbit `x`, on
the PSS plane with end sign `ε`, where `κ_u` is the cap class of `x` swept by `u` and `2n` is the
dimension of the manifold. For a nondegenerate orbit it is the index of the linearized Floer
operator at `u`
(`TauCeti.SmoothTwoForm.IsFloerPlane.exists_unitary_frame_isFredholm_and_index_eq_index`). -/
def index : ℤ :=
  (Module.finrank ℝ E / 2 : ℕ) + (match p with | .positive => 1 | .negative => -1) *
    CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, hu.capClass a c⟩

/-- The index of a Floer plane on the positive plane is `n + μ(x, κ_u)`. -/
@[simp] theorem index_positive (hu : IsFloerPlane σ .positive K J x.val u) :
    hu.index a hσ hc hHs = (Module.finrank ℝ E / 2 : ℕ) +
      CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, hu.capClass a c⟩ := by
  simp only [index, one_mul]

/-- The index of a Floer plane on the negative plane is `n - μ(x, κ_u)`. -/
@[simp] theorem index_negative (hu : IsFloerPlane σ .negative K J x.val u) :
    hu.index a hσ hc hHs = (Module.finrank ℝ E / 2 : ℕ) -
      CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, hu.capClass a c⟩ := by
  simp only [index, neg_one_mul, sub_eq_add_neg]

/-- The formula `n + ε μ(x, κ_u)` for the index of a Floer plane, in the real numbers, where the end
sign takes its values. In the integers it is
`TauCeti.SmoothTwoForm.IsFloerPlane.index_positive` and
`TauCeti.SmoothTwoForm.IsFloerPlane.index_negative`. -/
theorem cast_index :
    (hu.index a hσ hc hHs : ℝ) = (Module.finrank ℝ E / 2 : ℕ) +
      p.endSign * CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, hu.capClass a c⟩ := by
  cases p
  · rw [index_positive, Int.cast_add, Int.cast_natCast, endSign_positive, one_mul]
  · rw [index_negative, Int.cast_sub, Int.cast_natCast, endSign_negative, neg_one_mul,
      sub_eq_add_neg]

/-- **The index does not depend on the auxiliary homomorphisms** `a` and `c` on `H₂(M; ℤ)` that
define the cap classes: the grading of the cap class swept by the plane is the Conley–Zehnder index
of the cap that the plane defines, which sees neither. -/
theorem index_eq_index (a' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M) →+ ℝ)
    {c' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℤ}
    (hc' : ∀ y b, c' (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b) :
    hu.index a hσ hc hHs = hu.index a' hσ hc' hHs := by
  simp only [index, CappedOrbit.hamiltonianGrading, CappedOrbit.grading_def,
    SphericalCapClass.grading_def, capClass_def, PSSPlane.toSphericalCapClass_orbitCapClass,
    PSSPlane.capClass_def, SphericalCapClass.conleyZehnderIndex_mk]

variable {a}

/-- **The index on the positive plane at any cap class** `κ` of the orbit `x` is
`n + (μ(x, κ) + 2 c₁(κ_u - κ))`, where `κ_u` is the cap class swept by the plane. -/
theorem index_positive_eq_add_grading_add_chern (hu : IsFloerPlane σ .positive K J x.val u)
    (κ : OrbitCapClass a c x) :
    hu.index a hσ hc hHs = (Module.finrank ℝ E / 2 : ℕ) +
      (CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩ +
        2 * PeriodGroup.chern _ _ (hu.capClass a c -ᵥ κ)) := by
  rw [index_positive, eq_add_of_sub_eq'
    (CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading hσ hc hHs (hu.capClass a c) κ)]

/-- **The index on the negative plane at any cap class** `κ` of the orbit `x` is
`n - (μ(x, κ) + 2 c₁(κ_u - κ))`, where `κ_u` is the cap class swept by the plane. -/
theorem index_negative_eq_sub_grading_add_chern (hu : IsFloerPlane σ .negative K J x.val u)
    (κ : OrbitCapClass a c x) :
    hu.index a hσ hc hHs = (Module.finrank ℝ E / 2 : ℕ) -
      (CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩ +
        2 * PeriodGroup.chern _ _ (hu.capClass a c -ᵥ κ)) := by
  rw [index_negative, eq_add_of_sub_eq'
    (CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading hσ hc hHs (hu.capClass a c) κ)]

/-- **The index of a Floer plane at any cap class** `κ` of its orbit `x` is
`n + ε (μ(x, κ) + 2 c₁(κ_u - κ))`, where `κ_u` is the cap class swept by the plane, in the real
numbers, where the end sign takes its values. -/
theorem cast_index_eq_endSign_mul_grading_add_chern (κ : OrbitCapClass a c x) :
    (hu.index a hσ hc hHs : ℝ) = (Module.finrank ℝ E / 2 : ℕ) +
      p.endSign * (CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩ +
        2 * PeriodGroup.chern _ _ (hu.capClass a c -ᵥ κ)) := by
  rw [cast_index, eq_add_of_sub_eq'
    (CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading hσ hc hHs (hu.capClass a c) κ)]
  push_cast
  ring

/-- **The index of a Floer plane determines its cap class** if the first Chern number determines the
classes of the period group, for instance in a spherically monotone manifold: for a fixed PSS plane
sign, two Floer planes with the same orbit and the same index sweep out the same cap class. Their
perturbations and almost complex structures may be different. -/
theorem capClass_eq_of_index_eq
    (hinj : Injective (PeriodGroup.chern _ _ : SphericalPeriodGroup a c → ℤ))
    {K' : ℂ → M → ℂ →L[ℝ] ℝ} {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {v : ℝ × ℝ → M} (hv : IsFloerPlane σ p K' J' x.val v)
    (h : hv.index a hσ hc hHs = hu.index a hσ hc hHs) : hv.capClass a c = hu.capClass a c := by
  refine OrbitCapClass.vsub_eq_zero_iff_eq.1 (hinj ?_)
  rw [map_zero]
  cases p
  · rw [index_positive_eq_add_grading_add_chern (κ := hu.capClass a c), index_positive] at h
    lia
  · rw [index_negative_eq_sub_grading_add_chern (κ := hu.capClass a c), index_negative] at h
    lia

/-- **The parity of the index** of a Floer plane is that of `n + μ(x, κ)`, for any cap class `κ` of
its orbit. -/
theorem even_index_sub (κ : OrbitCapClass a c x) :
    Even (hu.index a hσ hc hHs - ((Module.finrank ℝ E / 2 : ℕ) +
      CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩)) := by
  rw [Int.even_iff]
  cases p
  · rw [index_positive_eq_add_grading_add_chern (κ := κ)]
    lia
  · rw [index_negative_eq_sub_grading_add_chern (κ := κ)]
    lia

section Fredholm

open CovariantDerivative TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold

attribute [local instance] InnerProductSpace.complexToReal

/-- **The index of a Floer plane is the Fredholm index of its linearized Floer operator.** Let
`(M, σ)` be a closed symplectic manifold, and let `K` and `J` be smooth Floer data on the PSS plane
`p`, equal beyond the height `T₀` of its end to `H(t) dt`, for a smooth one-periodic Hamiltonian
`H`, and to `J_e(t)`, with `J` compatible with `σ`. Let `u` be a Floer plane whose asymptotic loop
is a contractible nondegenerate orbit `x` of `H`, and let `F` be a complex inner product space of
the real dimension of `M`.

Then `u^* TM` has a `C⁴` unitary frame `χ` over the whole plane, modelled on `F`, in which the
linearized operator `D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)`, for the cylindrical metric of the plane and
the given torsion-free connection, is Fredholm of index `ind(u)`. In the same frame
`D_u : W^{1,q}(ℂ, F) → L^q(ℂ, F)` is Fredholm of index `ind(u)` for every `2 ≤ q < ∞`, and it is
onto if and only if it is onto for `q = 2`. Nothing is assumed about the derivatives of `u` along
the end. -/
theorem exists_unitary_frame_isFredholm_and_index_eq_index
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {T₀ : ℝ}
    {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJσ : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Compatible (J z x))
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
    (hx : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x.val 0)) :
    ∃ χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z),
      (∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 4 fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)) ∧
      IsSymplecticFrame σ (imInnerSymplecticForm F) u χ ∧
      (∀ z v, J z (u z) (χ z v) = χ z (Complex.I • v)) ∧
      let C := σ.floerFrameConformalJetCoeff cov cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) u
        fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))
      let D := (jetOperator 2 (volume.restrict univ) C).comp
        (H1 F univ cylindricalWeight).subtypeL
      D.IsFredholm ∧ D.index = hu.index a hσ hc hHs ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], 2 ≤ q → q ≠ ∞ →
        let Dq := (jetOperator q (areaMeasure univ cylindricalWeight) C).comp
          (W1p F univ cylindricalWeight q).subtypeL
        Dq.IsFredholm ∧ Dq.index = hu.index a hσ hc hHs ∧ (Surjective Dq ↔ Surjective D) := by
  have hJt (z : ℝ × ℝ) (x : M) := (hJσ z x).tames
  -- The structures of `J` are a smooth section, and `J_e` is `J` along a circle far out on the end.
  have hJ₄ (α : M) : ContDiffOn ℝ (4 : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target) := (hJ α).of_le (by exact_mod_cast le_top)
  have hJs (z : ℝ × ℝ) (y : M) :=
    contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hJ₄ y) (Filter.univ_mem (f := 𝓝 z))
  have hJₑs := contMDiff_mk_of_contDiffOn_almostComplexInChartAt_of_eq isOpen_univ hJ₄
    (φ := fun t ↦ realChart p.cylindricalEndLift (p.endSign * T₀, t))
    ((contDiff_realChart p.contDiff_cylindricalEndLift).comp
      (contDiff_const.prodMk contDiff_id)) (fun _ ↦ mem_univ _)
    fun t ↦ hJe (p.endSign * T₀, t) (by rw [← mul_assoc, endSign_mul_endSign, one_mul])
  obtain ⟨χ, hχ, hχσ, hχJ, hD, hind, hq⟩ :=
    p.exists_unitary_frame_isFredholm_and_index_eq (ω := a) hσ hF hc cov htor hH hHs hKH hJσ hJe
      hJₑs (fun z ↦ hJs z _) (fun v z ↦ (hK v (z, u z)).of_le (by simp)) hu.isComplexLinearMap hx
      ((hu.contMDiff hσ.isNondegenerate hK hJ).of_le (by simp)) (fun t ↦ hu.tendsto t)
      (fun t _ ↦ (hu.tendsto_curveVelocity_fst hσ.isNondegenerate hK hKH hH hHs hJ hJt hJe
        t).mono_left (prod_mono le_rfl nhdsWithin_le_nhds))
  have hn : Module.finrank ℂ F = Module.finrank ℝ E / 2 := by
    rw [← hF, finrank_real_of_complex]
    lia
  have hi := hind (hu.capClass a c)
  dsimp only at hi
  rw [← hu.capClass_def a c, OrbitCapClass.vsub_self, map_zero, Int.cast_zero, mul_zero, add_zero,
    hn] at hi
  -- The two gradings differ only in the proofs of smoothness of the slices `H(t)` that they take.
  have hi' := Int.cast_injective (α := ℝ) (hi.trans (hu.cast_index a hσ hc hHs).symm)
  exact ⟨χ, hχ, hχσ, hχJ, hD, hi', fun q _ h₂ hqt ↦
    ⟨(hq q h₂ hqt).1, (hq q h₂ hqt).2.1.trans hi', (hq q h₂ hqt).2.2⟩⟩

end Fredholm

end TauCeti.SmoothTwoForm.IsFloerPlane
