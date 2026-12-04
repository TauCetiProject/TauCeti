/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Immersion.ModelChange
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent

/-!
# The two-torus as a Riemann surface

For positive periods `p` and `q`, the torus `ℝ / pℤ × ℝ / qℤ` with its standard almost complex
structure `a ∂_s + b ∂_t ↦ -b ∂_s + a ∂_t`
(`TauCeti.SmoothAlmostComplexStructure.addCircleProd p q`) is the complex torus `ℂ ⧸ Λ` of the
rectangular lattice `Λ = pℤ + qiℤ` (`TauCeti.rectangularLattice p q`). Concretely,
`z ↦ ([Re z], [Im z])` induces an additive isomorphism
`ℂ ⧸ Λ ≃ ℝ / pℤ × ℝ / qℤ` (`TauCeti.rectangularLatticeQuotientAddEquiv`), which is a `C^n`
diffeomorphism for every `n`, analytic included
(`TauCeti.rectangularLatticeQuotientDiffeomorph`), and which is pseudoholomorphic from the complex
structure of `ℂ ⧸ Λ` to the standard structure of the torus
(`TauCeti.isPseudoholomorphic_rectangularLatticeQuotientAddEquiv`). Both directions are read
through the covering maps `ℂ → ℂ ⧸ Λ` and `ℝ × ℝ → ℝ / pℤ × ℝ / qℤ`, which are local
diffeomorphisms; along them the isomorphism is the real-linear identification
`ℂ ≃ ℝ × ℝ`, `z ↦ (Re z, Im z)`, which carries multiplication by `i` to `(a, b) ↦ (-b, a)`.

So the torus `ℝ / pℤ × ℝ / qℤ` carries an honest Riemann surface structure, compact and
connected, compatible with its standard almost complex structure. This is what turns a torus
parametrized by real circle coordinates into an embedded pseudoholomorphic curve in the sense of
`TauCeti.EmbeddedPseudoholomorphicCurve`, whose parametrizing surfaces are Riemann surfaces: an
injective `C¹` immersion `u : ℝ / pℤ × ℝ / qℤ → X` that is pseudoholomorphic for the standard
structure becomes the embedded curve `u ∘ (ℂ ⧸ Λ ≃ ℝ / pℤ × ℝ / qℤ)`
(`TauCeti.EmbeddedPseudoholomorphicCurve.ofAddCircleProd`), and its image is an embedded
pseudoholomorphic image (`TauCeti.IsPseudoholomorphic.isEmbeddedPseudoholomorphicImage_range`),
a possible component of a configuration of curves. The orbit tori `(s, t) ↦ (s, [t, x])` of a
symplectic suspension are of this kind.

## Main definitions

* `TauCeti.rectangularLattice p q`: the lattice `pℤ + qiℤ` of `ℂ`.
* `TauCeti.rectangularLatticeQuotientAddEquiv p q`: the isomorphism `ℂ ⧸ Λ ≃ ℝ / pℤ × ℝ / qℤ`,
  `[z] ↦ ([Re z], [Im z])`.
* `TauCeti.rectangularLatticeQuotientDiffeomorph p q n`: the same map as a `C^n` diffeomorphism.
* `TauCeti.EmbeddedPseudoholomorphicCurve.ofAddCircleProd`: an injective pseudoholomorphic
  immersion of the torus as an embedded pseudoholomorphic curve.

## Main results

* `TauCeti.mem_rectangularLattice_iff`: `z ∈ Λ` exactly when `[Re z] = 0` and `[Im z] = 0`.
* `TauCeti.isPseudoholomorphic_rectangularLatticeQuotientAddEquiv`: the isomorphism is
  pseudoholomorphic.
* `TauCeti.IsPseudoholomorphic.isEmbeddedPseudoholomorphicImage_range`: the image of an injective
  pseudoholomorphic immersion of the torus is an embedded pseudoholomorphic image.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §1 (tori `ℂ ⧸ Λ` as Riemann surfaces).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.2 (almost complex structures and the standard structure of the plane).
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

variable (p q : ℝ)

/-- The additive map `z ↦ ([Re z], [Im z])` from `ℂ` onto `ℝ / pℤ × ℝ / qℤ`. -/
private def addCircleProdMk : ℂ →+ AddCircle p × AddCircle q :=
  ((QuotientAddGroup.mk' _).comp Complex.reAddGroupHom).prod
    ((QuotientAddGroup.mk' _).comp Complex.imAddGroupHom)

private theorem addCircleProdMk_apply (z : ℂ) :
    addCircleProdMk p q z = ((z.re : AddCircle p), (z.im : AddCircle q)) :=
  (rfl)

private theorem addCircleProdMk_surjective : Surjective (addCircleProdMk p q) := by
  rintro ⟨a, b⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨⟨s, t⟩, rfl⟩

variable [hp : Fact (0 < p)] [hq : Fact (0 < q)]

/-- The basis `(p, q i)` of `ℂ` over `ℝ`. -/
private def rectangularBasis : Module.Basis (Fin 2) ℝ ℂ :=
  Complex.basisOneI.isUnitSMul (w := ![p, q]) fun i ↦ by
    fin_cases i
    · exact isUnit_iff_ne_zero.2 hp.out.ne'
    · exact isUnit_iff_ne_zero.2 hq.out.ne'

private theorem rectangularBasis_zero : rectangularBasis p q 0 = p := by
  simp [rectangularBasis, Module.Basis.isUnitSMul_apply]

private theorem rectangularBasis_one : rectangularBasis p q 1 = q * Complex.I := by
  simp [rectangularBasis, Module.Basis.isUnitSMul_apply]

/-- The rectangular lattice `pℤ + qiℤ` of `ℂ`, the additive subgroup generated by `p` and `q i`.
The quotient `ℂ ⧸ (pℤ + qiℤ)` is the torus `ℝ / pℤ × ℝ / qℤ`
(`TauCeti.rectangularLatticeQuotientAddEquiv`). -/
def rectangularLattice : AddSubgroup ℂ :=
  (Submodule.span ℤ (range (rectangularBasis p q))).toAddSubgroup

instance : DiscreteTopology (rectangularLattice p q) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range (rectangularBasis p q))).toAddSubgroup)

instance : IsZLattice ℝ (rectangularLattice p q).toIntSubmodule :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (range (rectangularBasis p q))))

/-- The torus `ℂ ⧸ (pℤ + qiℤ)` is connected, as the image of `ℂ`. -/
instance : ConnectedSpace (ℂ ⧸ rectangularLattice p q) :=
  QuotientAddGroup.mk_surjective.connectedSpace continuous_quotient_mk'

/-- A complex number lies in the lattice `pℤ + qiℤ` exactly when its real part vanishes in
`ℝ / pℤ` and its imaginary part in `ℝ / qℤ`, that is, when they are integer multiples of `p` and
`q`. -/
theorem mem_rectangularLattice_iff {z : ℂ} :
    z ∈ rectangularLattice p q ↔ (z.re : AddCircle p) = 0 ∧ (z.im : AddCircle q) = 0 := by
  rw [rectangularLattice, Submodule.mem_toAddSubgroup, ← Prod.mk_eq_zero, ← addCircleProdMk_apply]
  constructor
  · intro hz
    -- The lattice lies in the kernel of the additive map `z ↦ ([Re z], [Im z])`, which contains
    -- the two generators `p` and `q i`.
    refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy ↦ ?_)
      (fun n x _ hx ↦ ?_) hz
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · simp [addCircleProdMk_apply, rectangularBasis_zero]
      · simp [addCircleProdMk_apply, rectangularBasis_one]
    · rw [map_add, hx, hy, add_zero]
    · rw [map_zsmul, hx, smul_zero]
  · intro hz
    simp only [addCircleProdMk_apply, Prod.mk_eq_zero, AddCircle.coe_eq_zero_iff] at hz
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hz
    have hz : z = m • rectangularBasis p q 0 + n • rectangularBasis p q 1 := by
      apply Complex.ext <;> simp [rectangularBasis_zero, rectangularBasis_one, ← hm, ← hn]
    rw [hz]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- The lattice `pℤ + qiℤ` is the kernel of `z ↦ ([Re z], [Im z])`. -/
private theorem rectangularLattice_eq_ker :
    rectangularLattice p q = (addCircleProdMk p q).ker := by
  ext z
  rw [mem_rectangularLattice_iff, AddMonoidHom.mem_ker, addCircleProdMk_apply, Prod.mk_eq_zero]

/-- **The torus `ℝ / pℤ × ℝ / qℤ` is the complex torus `ℂ ⧸ (pℤ + qiℤ)`.** The map
`[z] ↦ ([Re z], [Im z])` is an additive isomorphism
(`TauCeti.rectangularLatticeQuotientAddEquiv_mk`); it is a diffeomorphism
(`TauCeti.rectangularLatticeQuotientDiffeomorph`) and pseudoholomorphic
(`TauCeti.isPseudoholomorphic_rectangularLatticeQuotientAddEquiv`). -/
def rectangularLatticeQuotientAddEquiv : ℂ ⧸ rectangularLattice p q ≃+ AddCircle p × AddCircle q :=
  (QuotientAddGroup.quotientAddEquivOfEq (rectangularLattice_eq_ker p q)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (addCircleProdMk_surjective p q))

@[simp]
theorem rectangularLatticeQuotientAddEquiv_mk (z : ℂ) :
    rectangularLatticeQuotientAddEquiv p q z = ((z.re : AddCircle p), (z.im : AddCircle q)) :=
  (rfl)

/-- Along the covering maps `ℂ → ℂ ⧸ (pℤ + qiℤ)` and `ℝ × ℝ → ℝ / pℤ × ℝ / qℤ`, the isomorphism
`TauCeti.rectangularLatticeQuotientAddEquiv` is the identification `z ↦ (Re z, Im z)` of `ℂ` with
`ℝ × ℝ`. -/
theorem rectangularLatticeQuotientAddEquiv_comp_mk :
    rectangularLatticeQuotientAddEquiv p q ∘
        ((↑) : ℂ → ℂ ⧸ rectangularLattice p q) =
      Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q) ∘ Complex.equivRealProdCLM :=
  funext fun z ↦ rectangularLatticeQuotientAddEquiv_mk p q z

/-- Along the covering maps `ℝ × ℝ → ℝ / pℤ × ℝ / qℤ` and `ℂ → ℂ ⧸ (pℤ + qiℤ)`, the inverse of
`TauCeti.rectangularLatticeQuotientAddEquiv` is the identification `(a, b) ↦ a + b i` of
`ℝ × ℝ` with `ℂ`. -/
theorem rectangularLatticeQuotientAddEquiv_symm_comp_prodMap :
    (rectangularLatticeQuotientAddEquiv p q).symm ∘
        Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q) =
      ((↑) : ℂ → ℂ ⧸ rectangularLattice p q) ∘ Complex.equivRealProdCLM.symm :=
  funext fun z ↦ (AddEquiv.symm_apply_eq _).2 <| by
    rw [Function.comp_apply, rectangularLatticeQuotientAddEquiv_mk]
    ext <;> simp

/-- The isomorphism `ℂ ⧸ (pℤ + qiℤ) ≃ ℝ / pℤ × ℝ / qℤ`, `[z] ↦ ([Re z], [Im z])`, as a `C^n`
diffeomorphism, for the quotient manifold structure of `ℂ ⧸ (pℤ + qiℤ)`, modelled on `ℂ` as a real
space, and the product of the circle manifolds. It is analytic for `n = ω`. -/
def rectangularLatticeQuotientDiffeomorph (n : ℕ∞ω) :
    Diffeomorph 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) (ℂ ⧸ rectangularLattice p q)
      (AddCircle p × AddCircle q) n where
  toEquiv := (rectangularLatticeQuotientAddEquiv p q).toEquiv
  contMDiff_toFun := by
    -- Read along the covering map of `ℂ ⧸ Λ`, the map is the composite of `z ↦ (Re z, Im z)` with
    -- the covering map of the torus.
    rw [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
      ← ((rectangularLattice p q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := n)
        ).contMDiff_comp_iff QuotientAddGroup.mk_surjective le_rfl,
      rectangularLatticeQuotientAddEquiv_comp_mk]
    exact (AddCircle.isLocalDiffeomorph_prodMap_coe p q n).contMDiff.comp
      Complex.equivRealProdCLM.contDiff.contMDiff
  contMDiff_invFun := by
    rw [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv_symm,
      ← (AddCircle.isLocalDiffeomorph_prodMap_coe p q n).contMDiff_comp_iff
        (AddCircle.prodMap_coe_surjective p q) le_rfl,
      rectangularLatticeQuotientAddEquiv_symm_comp_prodMap]
    exact ((rectangularLattice p q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := n)
      ).contMDiff.comp
      Complex.equivRealProdCLM.symm.contDiff.contMDiff

@[simp]
theorem coe_rectangularLatticeQuotientDiffeomorph (n : ℕ∞ω) :
    ⇑(rectangularLatticeQuotientDiffeomorph p q n) = rectangularLatticeQuotientAddEquiv p q :=
  (rfl)

/-- **The torus `ℝ / pℤ × ℝ / qℤ` is the Riemann surface `ℂ ⧸ (pℤ + qiℤ)`.** The isomorphism
`[z] ↦ ([Re z], [Im z])` is pseudoholomorphic from the complex structure of `ℂ ⧸ (pℤ + qiℤ)` to the
standard almost complex structure `a ∂_s + b ∂_t ↦ -b ∂_s + a ∂_t` of the torus. -/
theorem isPseudoholomorphic_rectangularLatticeQuotientAddEquiv :
    IsPseudoholomorphic
      (ofComplexManifold ℂ (ℂ ⧸ rectangularLattice p q))
      (addCircleProd p q) (rectangularLatticeQuotientAddEquiv p q) := by
  refine isPseudoholomorphic_iff.2 fun x ↦ ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- The covering map of `ℂ ⧸ Λ` is holomorphic and a local diffeomorphism, so it suffices that
  -- the composite with it, `z ↦ ([Re z], [Im z])`, is pseudoholomorphic.
  have hmk : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ)
      (ofComplexManifold ℂ (ℂ ⧸ rectangularLattice p q))
      (((↑) : ℂ → ℂ ⧸ rectangularLattice p q)) z :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2
      (((rectangularLattice p q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ)) (n := ∞)
        ).contMDiff.mdifferentiable (by simp) z)
  refine (((rectangularLattice p q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := ∞) z
    ).isPseudoholomorphicAt_comp_iff hmk).1 ?_
  rw [rectangularLatticeQuotientAddEquiv_comp_mk]
  exact (isPseudoholomorphic_iff.1 (isPseudoholomorphic_prodMap_coe p q) _).comp
    (isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM z)

/-! ### Embedded pseudoholomorphic tori -/

section Curve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X} {p q}
  {u : AddCircle p × AddCircle q → X}

omit [IsManifold I ∞ X] in
/-- Reparametrizing an immersion `u` of the torus `ℝ / pℤ × ℝ / qℤ` by
`ℂ ⧸ (pℤ + qiℤ) ≃ ℝ / pℤ × ℝ / qℤ` gives an immersion of `ℂ ⧸ (pℤ + qiℤ)`, modelled on `ℂ` as a
real space. -/
theorem isImmersion_comp_rectangularLatticeQuotientAddEquiv {n : ℕ∞ω}
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I n u) :
    Manifold.IsImmersion 𝓘(ℝ, ℂ) I n (u ∘ rectangularLatticeQuotientAddEquiv p q) := by
  rw [← coe_rectangularLatticeQuotientDiffeomorph p q n]
  refine Manifold.IsImmersionOfComplement.isImmersion (F := hu.complement) fun x ↦ ?_
  -- The diffeomorphism changes the model from `ℂ` to `ℝ × ℝ`, by the identification
  -- `z ↦ (Re z, Im z)` of the model spaces.
  refine isImmersionAtOfComplement_comp_diffeomorph_of_image_range_eq Complex.equivRealProdCLM
    ?_ (rectangularLatticeQuotientDiffeomorph p q n) le_rfl
    (hu.isImmersionOfComplement_complement _)
  rw [ModelWithCorners.range_eq_univ, ModelWithCorners.range_eq_univ, image_univ]
  exact Complex.equivRealProdCLM.surjective.range_eq

/-- **An embedded pseudoholomorphic torus.** An injective `C¹` immersion `u` of the torus
`ℝ / pℤ × ℝ / qℤ` which is pseudoholomorphic for the standard structure
`a ∂_s + b ∂_t ↦ -b ∂_s + a ∂_t` is an embedded pseudoholomorphic curve, parametrized by the
Riemann surface `ℂ ⧸ (pℤ + qiℤ)` through `[z] ↦ u([Re z], [Im z])`. -/
@[expose] def EmbeddedPseudoholomorphicCurve.ofAddCircleProd
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I 1 u) (hinj : Injective u)
    (hhol : IsPseudoholomorphic (addCircleProd p q) J u) : EmbeddedPseudoholomorphicCurve J where
  carrier := ℂ ⧸ rectangularLattice p q
  toFun := u ∘ rectangularLatticeQuotientAddEquiv p q
  isImmersion := isImmersion_comp_rectangularLatticeQuotientAddEquiv hu
  injective := hinj.comp (rectangularLatticeQuotientAddEquiv p q).injective
  isPseudoholomorphic := hhol.comp (isPseudoholomorphic_rectangularLatticeQuotientAddEquiv p q)

/-- The embedded pseudoholomorphic curve of an injective pseudoholomorphic immersion `u` of the
torus is parametrized by `[z] ↦ u([Re z], [Im z])` on `ℂ ⧸ (pℤ + qiℤ)`. -/
@[simp]
theorem EmbeddedPseudoholomorphicCurve.toFun_ofAddCircleProd
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I 1 u) (hinj : Injective u)
    (hhol : IsPseudoholomorphic (addCircleProd p q) J u) :
    (EmbeddedPseudoholomorphicCurve.ofAddCircleProd hu hinj hhol).toFun =
      u ∘ rectangularLatticeQuotientAddEquiv p q :=
  (rfl)

/-- The embedded pseudoholomorphic curve of an injective pseudoholomorphic immersion `u` of the
torus has the image of `u`. -/
theorem EmbeddedPseudoholomorphicCurve.range_toFun_ofAddCircleProd
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I 1 u) (hinj : Injective u)
    (hhol : IsPseudoholomorphic (addCircleProd p q) J u) :
    range (EmbeddedPseudoholomorphicCurve.ofAddCircleProd hu hinj hhol).toFun = range u := by
  rw [toFun_ofAddCircleProd]
  exact (rectangularLatticeQuotientAddEquiv p q).surjective.range_comp u

/-- **The image of an embedded pseudoholomorphic torus.** The image of an injective `C¹` immersion
of the torus `ℝ / pℤ × ℝ / qℤ` which is pseudoholomorphic for its standard almost complex structure
is an embedded pseudoholomorphic image. -/
theorem IsPseudoholomorphic.isEmbeddedPseudoholomorphicImage_range
    (hhol : IsPseudoholomorphic (addCircleProd p q) J u)
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I 1 u) (hinj : Injective u) :
    IsEmbeddedPseudoholomorphicImage J (range u) :=
  isEmbeddedPseudoholomorphicImage_iff.2 ⟨.ofAddCircleProd hu hinj hhol,
    EmbeddedPseudoholomorphicCurve.range_toFun_ofAddCircleProd _ _ _⟩

end Curve

end TauCeti
