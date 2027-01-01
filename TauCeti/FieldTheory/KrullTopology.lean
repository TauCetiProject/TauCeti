/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.Algebra.GroupAction.AlgHom
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
public import TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.Algebra.Hom
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.GroupTheory.GroupAction.Effective

/-!
# Openness, local constancy and conjugation for the Krull topology

`Mathlib/FieldTheory/KrullTopology.lean` supplies the Krull topology on `Gal(L/K)`. For an element
`x` integral over `K`, the orbit map `σ ↦ σ x` is locally constant. Consequently, a unit whose
underlying element is integral over `K` has an open stabilizer. Both results apply to arbitrary
field extensions `L/K`, including transcendental extensions. An isomorphism of extensions
`L ≃ₐ[K] L'` conjugates `Gal(L/K)` onto `Gal(L'/K)` continuously, so Galois groups of isomorphic
extensions are isomorphic as topological groups. More generally, conjugation along ring isomorphisms
`K ≃+* K'` and `L ≃+* L'` compatible with the algebra maps is continuous; for `K = K'` and `L = L'`
this covers conjugation by a ring automorphism of `L` that moves `K`, such as a complex conjugation
over a CM field.

Through Mathlib's `continuousSMul_iff_stabilizer_isOpen` this is what makes the units of an
algebraic extension a *discrete module* over the Galois group, in the sense continuous cohomology
asks for; `TauCeti.unitsCoeff_continuousSMul` is that consequence for a separable closure. The
additive counterpart is `TauCeti.continuousSMul_forcedDiscrete`: an algebraic extension `L`, with
the discrete topology imposed by `TauCeti.ForcedDiscrete`, is a discrete `Gal(L/K)`-module.

## Main results

* `krullTopology.instNonarchimedeanGroup`: the open subgroups of `Gal(L/K)` form a basis of
  neighbourhoods of `1`.
* `IsIntegral.isLocallyConstant_apply`: for `x` integral over `K`, the orbit map
  `σ ↦ σ x` on `Gal(L/K)` is locally constant.
* `Matrix.isLocallyConstant_map`: the orbit map of a finite matrix with integral entries is
  locally constant.
* `IsLocallyConstant.of_mul_eq_of_fixes`: a function on `Gal(L/K)` invariant under right
  multiplication by the automorphisms fixing a finite set of integral elements is locally constant.
* `Units.stabilizer_isOpen_of_isIntegral`: the stabilizer of a unit of `L` whose underlying
  element is integral over `K` is open in `Gal(L/K)`.
* `TauCeti.continuousSMul_units_of_isIntegral`: the Galois action on the discrete units of an
  algebraic extension is continuous.
* `AlgHom.stabilizer_isOpen_of_finiteType`: the stabilizer of a point `A →ₐ[K] L` with integral
  values of a `K`-algebra of finite type, under the postcomposition action of `Gal(L/K)`, is open.
* `AlgHom.stabilizer_isOpen`: the stabilizer of a point `A →ₐ[K] L` of a finite-dimensional
  `K`-algebra, under the postcomposition action of `Gal(L/K)`, is open.
* `AlgHom.isOpen_ker_toPermHom`: the kernel of this action on all the points is open.
* `AlgEquiv.autCongr_mem_fixingSubgroup_iff`: conjugation by `e : L ≃ₐ[K] L'` carries the
  subgroup fixing `e⁻¹(E)` onto the subgroup fixing `E`.
* `AlgEquiv.continuous_autCongr`: an isomorphism of field extensions `L ≃ₐ[K] L'` induces a
  continuous isomorphism `Gal(L/K) ≃* Gal(L'/K)` by conjugation.
* `AlgEquiv.autCongrContinuousMulEquiv`: that conjugation, as an isomorphism of topological
  groups `Gal(L/K) ≃ₜ* Gal(L'/K)`.
* `RingEquiv.continuous_algAutCongr`: conjugation `Gal(L/K) ≃* Gal(L'/K')` along ring isomorphisms
  `K ≃+* K'` and `L ≃+* L'` compatible with the algebra maps is continuous; the isomorphism of `L`
  need not be `K`-linear.
* `RingEquiv.algAutCongrContinuousMulEquiv`: that conjugation, as an isomorphism of topological
  groups `Gal(L/K) ≃ₜ* Gal(L'/K')`, with
  `RingEquiv.algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply` for its action on
  `Field.absoluteGaloisGroup K`, and
  `RingEquiv.topologicalAbelianizationCongr_algAutCongrContinuousMulEquiv_mk` for its action on
  classes in the topological abelianization.
* `RingEquiv.conjAbsoluteGaloisGroup`: that conjugation for a ring isomorphism
  `AlgebraicClosure F ≃+* AlgebraicClosure F'` carrying `F` onto `F'`, as an isomorphism
  `Field.absoluteGaloisGroup F ≃ₜ* Field.absoluteGaloisGroup F'`, with inverse
  `RingEquiv.conjAbsoluteGaloisGroup_symm`.
* `AlgEquiv.eq_of_eq_on_basis`: a `K`-algebra automorphism of `E` fixing `algebraMap F E (b i)`
  for every vector of a `K`-basis `b` of `F` fixes `algebraMap F E` pointwise.
* `AlgEquiv.eventually_fix_algebraMap_of_finite`: for a finite-dimensional extension `F/K` inside
  `E` whose image is integral over `M`, automorphisms of `E/M` near `1` in the Krull topology fix
  `algebraMap F E` pointwise for any `g : Gal(E/K)` agreeing with them on `E`.
* `MonoidHom.continuous_of_algebraMap_apply_eq`: a homomorphism `Gal(E/M) →* Gal(H/K)` that is
  compatible with the actions on `H` and `E` is continuous.
* `AlgEquiv.continuous_restrictScalarsHom`: restriction of scalars `Gal(E/L) →* Gal(E/K)` is
  continuous for the Krull topologies on any tower of fields `E/L/K`.
* `AlgEquiv.isEmbedding_restrictScalarsHom`: for a tower `Ω / K / F` with `K` algebraic over `F`,
  restriction of scalars `Gal(Ω/K) →* Gal(Ω/F)` is a topological embedding.
* `IntermediateField.fixingSubgroupContinuousMulEquiv`: for `E` algebraic over `F`, Mathlib's
  `IntermediateField.fixingSubgroupEquiv`, as an isomorphism of topological groups.
* `IntermediateField.isOpen_ker_comp_restrictNormalHom`: an additive homomorphism from
  `Gal(E/K)` for a finite normal intermediate field `E`, read on `Gal(L/K)` through restriction,
  has open kernel.
* `TauCeti.continuousSMul_forcedDiscrete`: for an algebraic extension `L/K`, `ForcedDiscrete L` is
  a discrete `Gal(L/K)`-module.
-/

public section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The Galois group of any field extension is a nonarchimedean group for the Krull topology: the
fixing subgroups of the finite subextensions are open and form a basis of neighbourhoods of `1`. -/
instance krullTopology.instNonarchimedeanGroup : NonarchimedeanGroup Gal(L/K) where
  is_nonarchimedean U hU :=
    have ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K L U).mp hU
    ⟨⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩, hE⟩

open scoped IntermediateField Pointwise Topology in
/-- The orbit map of an integral element is locally constant for the Krull topology.
The extension `L/K` may be transcendental. -/
theorem IsIntegral.isLocallyConstant_apply {x : L} (hx : IsIntegral K x) :
    IsLocallyConstant fun σ : Gal(L/K) ↦ σ x := by
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ ?_
  have hmem : σ₀ ∈ σ₀ • (K⟮x⟯.fixingSubgroup : Set Gal(L/K)) := ⟨1, one_mem _, mul_one σ₀⟩
  filter_upwards [(K⟮x⟯.fixingSubgroup_isOpen.leftCoset σ₀).mem_nhds hmem]
  rintro _ ⟨τ, hτ, rfl⟩
  simp only [smul_eq_mul, AlgEquiv.mul_apply]
  rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ x
    (IntermediateField.mem_adjoin_simple_self K x)]

/-- **The orbit map of a finite matrix with integral entries is locally constant** for the Krull
topology: `σ ↦ M.map σ`, the entrywise action of `Gal(L/K)` on `M`, is locally constant. -/
theorem Matrix.isLocallyConstant_map {m n : Type*} [Finite m] [Finite n]
    {M : Matrix m n L} (hM : ∀ i j, IsIntegral K (M i j)) :
    IsLocallyConstant fun σ : Gal(L/K) ↦ M.map σ := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ ?_
  filter_upwards [Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
    (IsLocallyConstant.iff_eventually_eq _).1 (hM i j).isLocallyConstant_apply σ₀] with σ hσ
  exact Matrix.ext fun i j ↦ hσ i j

/-- **A function invariant under the subgroup fixing a finite set is locally constant** for the
Krull topology: if `f (σ * u) = f σ` whenever `u` fixes every element of a finite set `s` of
elements integral over `K`, then `f` is locally constant on `Gal(L/K)`. The extension `L/K` may be
transcendental. -/
theorem IsLocallyConstant.of_mul_eq_of_fixes {X : Type*} {f : Gal(L/K) → X} (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x)
    (hf : ∀ σ u : Gal(L/K), (∀ x ∈ s, u x = x) → f (σ * u) = f σ) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ ?_
  filter_upwards [(Filter.eventually_all_finset s).2 fun x hx ↦
    (IsLocallyConstant.iff_eventually_eq _).1 (hs x hx).isLocallyConstant_apply σ₀] with σ hσ
  -- `σ = σ₀ * u`, where `u = σ₀⁻¹ * σ` fixes `s`
  have h := hf σ₀ (σ₀⁻¹ * σ) fun x hx ↦ by
    rw [AlgEquiv.mul_apply, hσ x hx, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  rwa [mul_inv_cancel_left] at h

/-- The stabilizer of a unit whose underlying element is integral over `K` is open for the
Krull topology. The extension `L/K` may be transcendental. -/
theorem Units.stabilizer_isOpen_of_isIntegral (u : Lˣ) (hu : IsIntegral K (u : L)) :
    IsOpen (MulAction.stabilizer Gal(L/K) u : Set Gal(L/K)) := by
  convert hu.isLocallyConstant_apply.isOpen_fiber (u : L) using 1
  ext σ
  simp [MulAction.mem_stabilizer_iff, Units.ext_iff]

/-- **The stabilizer of an integral point of an algebra of finite type is open.** For an algebra `A`
of finite type over `K` and a point `φ : A →ₐ[K] L` with values integral over `K`, the subgroup of
`Gal(L/K)` fixing `φ` is open in the Krull topology: `σ • φ` depends only on the values of `σ` at
the images of finitely many generators of `A`. The extension `L/K` may be transcendental. -/
theorem AlgHom.stabilizer_isOpen_of_finiteType {A : Type*} [Semiring A] [Algebra K A]
    [Algebra.FiniteType K A] (φ : A →ₐ[K] L) (hφ : ∀ a, IsIntegral K (φ a)) :
    IsOpen (MulAction.stabilizer Gal(L/K) φ : Set Gal(L/K)) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := A)
  have h : IsLocallyConstant fun σ : Gal(L/K) ↦ σ • φ := by
    refine IsLocallyConstant.of_mul_eq_of_fixes (s.image φ)
      (Finset.forall_mem_image.2 fun a _ ↦ hφ a) fun σ τ hτ ↦ ?_
    rw [mul_smul, AlgHom.ext_of_adjoin_eq_top hs (φ₁ := τ • φ) (φ₂ := φ) fun a ha ↦
      (AlgEquiv.smul_algHom_apply τ φ a).trans (hτ _ (Finset.mem_image_of_mem _ ha))]
  exact h.isOpen_fiber φ

/-- **The stabilizer of a point of a finite algebra is open.** For a finite-dimensional algebra
`A` over `K`, the subgroup of `Gal(L/K)` fixing a point `φ : A →ₐ[K] L` is open in the Krull
topology. The extension `L/K` may be transcendental. -/
theorem AlgHom.stabilizer_isOpen {A : Type*} [Semiring A] [Algebra K A] [Module.Finite K A]
    (φ : A →ₐ[K] L) : IsOpen (MulAction.stabilizer Gal(L/K) φ : Set Gal(L/K)) :=
  φ.stabilizer_isOpen_of_finiteType fun a ↦
    by simpa using (IsIntegral.of_finite K (φ.rangeRestrict a)).map φ.range.val

/-- For a finite-dimensional `K`-algebra `A`, the kernel of the postcomposition action of
`Gal(L/K)` on `A →ₐ[K] L` is open in the Krull topology. -/
theorem AlgHom.isOpen_ker_toPermHom {A : Type*} [Semiring A] [Algebra K A] [Module.Finite K A] :
    IsOpen ((MulAction.toPermHom Gal(L/K) (A →ₐ[K] L)).ker : Set Gal(L/K)) := by
  rw [TauCeti.ker_toPermHom_eq_iInf_stabilizer, Subgroup.coe_iInf]
  let := Algebra.semiringToRing K (A := A)
  exact isOpen_iInter_of_finite fun φ ↦ φ.stabilizer_isOpen

/-- An additive homomorphism from `Gal(E/K)` for a finite normal intermediate field `E`,
composed with restriction from `Gal(L/K)`, has open kernel. -/
theorem IntermediateField.isOpen_ker_comp_restrictNormalHom {A : Type*} [AddZeroClass A]
    (E : IntermediateField K L) [FiniteDimensional K E] [Normal K E]
    (χ : Additive Gal(E/K) →+ A) :
    IsOpen ((χ.comp (AlgEquiv.restrictNormalHom (K₁ := L) E).toAdditive).ker :
      Set (Additive Gal(L/K))) := by
  refine AddSubgroup.isOpen_mono (H₁ := Subgroup.toAddSubgroup E.fixingSubgroup)
    (fun x hx ↦ ?_) (E.fixingSubgroup_isOpen.preimage continuous_toMul)
  rw [Additive.mem_toAddSubgroup, ← IntermediateField.restrictNormalHom_ker,
    MonoidHom.mem_ker] at hx
  simp [hx]

/-- **Conjugation transports fixing subgroups.** For an isomorphism `e : L ≃ₐ[K] L'` of field
extensions of `K`, the conjugate `e ∘ σ ∘ e⁻¹` of `σ ∈ Gal(L/K)` fixes an intermediate field `E`
of `L'` exactly when `σ` fixes `e⁻¹(E)`. -/
theorem AlgEquiv.autCongr_mem_fixingSubgroup_iff {L' : Type*} [Field L'] [Algebra K L']
    (e : L ≃ₐ[K] L') (E : IntermediateField K L') {σ : Gal(L/K)} :
    e.autCongr σ ∈ E.fixingSubgroup ↔ σ ∈ (E.map e.symm.toAlgHom).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h _ ⟨x, hx, hxy⟩ ↦ ?_, fun h x hx ↦ ?_⟩
  · have hσ := h x hx
    rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      ← AlgEquiv.eq_symm_apply] at hσ
    rwa [← hxy]
  · rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      h (e.symm x) ⟨x, hx, rfl⟩, AlgEquiv.apply_symm_apply]

/-- **Conjugation along compatible ring isomorphisms is continuous for the Krull topologies.**
For ring isomorphisms `e : K ≃+* K'` and `eL : L ≃+* L'` commuting with the algebra maps, the
isomorphism `RingEquiv.algAutCongr e eL heL : σ ↦ eL ∘ σ ∘ eL⁻¹` of `Gal(L/K)` onto `Gal(L'/K')` is
continuous: its conjugate of an automorphism fixing the images under `eL⁻¹` of a finite spanning set
of a finite extension `F` of `K'` in `L'` fixes `F`, and these images generate a finite extension
of `K` in `L`. Here `eL` need not be `K`-linear, as for a complex conjugation of `L` over a CM
field `K = K'`. The extensions may be transcendental. -/
theorem RingEquiv.continuous_algAutCongr {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
    (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    Continuous (algAutCongr e eL heL) := by
  have heL' := symm_apply_algebraMap_of_compat heL
  refine continuous_of_continuousAt_one (algAutCongr e eL heL) fun U hU ↦ ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨F, _, hFU⟩ := hU
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K') (M := F)
  let F' := IntermediateField.adjoin K ((fun x : F ↦ eL.symm x) '' s)
  have : FiniteDimensional K F' := by
    have : _root_.Finite ((fun x : F ↦ eL.symm x) '' s) := (s.finite_toSet.image _).to_subtype
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨x, -, rfl⟩
    exact ((IsIntegral.of_finite K' x).map F.val).map_of_comp_eq (e.symm : K' →+* K)
      (eL.symm : L' →+* L) (RingHom.ext fun c ↦ (heL' c).symm)
  refine Filter.mem_map.2 <| (krullTopology_mem_nhds_one_iff K L _).2
    ⟨F', inferInstance, fun σ hσ ↦ hFU ?_⟩
  -- the conjugate of `σ` fixes the spanning set `s`, hence all of `F`
  have hσF : ((algAutCongr e eL heL σ).toAlgHom.comp F.val).toLinearMap = F.val.toLinearMap :=
    LinearMap.ext_on hs fun x hx ↦ by
      have hfix := (IntermediateField.mem_fixingSubgroup_iff F' σ).1 hσ (eL.symm x)
        (IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩)
      simp [hfix]
  exact (IntermediateField.mem_fixingSubgroup_iff F _).2 fun x hx ↦ by
    simpa using LinearMap.congr_fun hσF ⟨x, hx⟩

/-- **Conjugation along compatible ring isomorphisms is an isomorphism of topological groups.**
Bundles `RingEquiv.algAutCongr` and `RingEquiv.continuous_algAutCongr` as a `ContinuousMulEquiv`
for the Krull topologies. -/
def RingEquiv.algAutCongrContinuousMulEquiv {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
    (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    Gal(L/K) ≃ₜ* Gal(L'/K') where
  toMulEquiv := algAutCongr e eL heL
  continuous_toFun := continuous_algAutCongr e eL heL
  continuous_invFun :=
    (continuous_algAutCongr e.symm eL.symm (symm_apply_algebraMap_of_compat heL)).congr
      fun g ↦ (DFunLike.congr_fun (algAutCongr_symm e eL heL) g).symm

/-- Evaluating `RingEquiv.algAutCongrContinuousMulEquiv` agrees with `RingEquiv.algAutCongr`. -/
@[simp]
theorem RingEquiv.algAutCongrContinuousMulEquiv_apply {K' L' : Type*} [Field K'] [Field L']
    [Algebra K' L'] (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (g : Gal(L/K)) :
    algAutCongrContinuousMulEquiv e eL heL g = algAutCongr e eL heL g :=
  (rfl)

/-- `RingEquiv.algAutCongrContinuousMulEquiv_apply` for `σ : Field.absoluteGaloisGroup K`. The type
`Field.absoluteGaloisGroup K` is a plain definition, definitionally `Gal(AlgebraicClosure K/K)`, so
the general lemma does not match when the conjugation is coerced to a function on `G_K`. -/
@[simp]
theorem RingEquiv.algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply {K' : Type*} [Field K']
    (e : K ≃+* K') (eL : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (heL : ∀ c : K, eL (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c)) (σ : Field.absoluteGaloisGroup K) :
    DFunLike.coe (F := Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup K')
        (algAutCongrContinuousMulEquiv e eL heL) σ =
      algAutCongr e eL heL σ :=
  (rfl)

/-- Conjugation `g ↦ σ g σ⁻¹` from `G_F` to `G_F'` by a ring isomorphism `σ : F^alg ≃+* F'^alg`
restricting to an isomorphism `τ : F ≃+* F'`, as an isomorphism of topological groups. This is
`RingEquiv.algAutCongrContinuousMulEquiv τ σ hσ`, typed as an isomorphism from
`Field.absoluteGaloisGroup F` to `Field.absoluteGaloisGroup F'`. -/
noncomputable abbrev RingEquiv.conjAbsoluteGaloisGroup {F F' : Type*} [Field F] [Field F']
    (τ : F ≃+* F') (σ : AlgebraicClosure F ≃+* AlgebraicClosure F')
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F' _ (τ x)) :
    Field.absoluteGaloisGroup F ≃ₜ* Field.absoluteGaloisGroup F' :=
  algAutCongrContinuousMulEquiv τ σ hσ

/-- The underlying `MulEquiv` of `RingEquiv.algAutCongrContinuousMulEquiv` is
`RingEquiv.algAutCongr`. -/
@[simp]
theorem RingEquiv.toMulEquiv_algAutCongrContinuousMulEquiv {K' L' : Type*} [Field K'] [Field L']
    [Algebra K' L'] (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    (algAutCongrContinuousMulEquiv e eL heL : Gal(L/K) ≃* Gal(L'/K')) = algAutCongr e eL heL :=
  (rfl)

/-- The inverse of `RingEquiv.algAutCongrContinuousMulEquiv` is conjugation along the inverse
isomorphisms. -/
@[simp]
theorem RingEquiv.algAutCongrContinuousMulEquiv_symm {K' L' : Type*} [Field K'] [Field L']
    [Algebra K' L'] (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    (algAutCongrContinuousMulEquiv e eL heL).symm =
      algAutCongrContinuousMulEquiv e.symm eL.symm (symm_apply_algebraMap_of_compat heL) :=
  ContinuousMulEquiv.ext fun g ↦ DFunLike.congr_fun (algAutCongr_symm e eL heL) g

/-- The inverse of the conjugation `G_F ≃ₜ* G_F'` by `σ` is the conjugation by `σ⁻¹`. -/
@[simp]
theorem RingEquiv.conjAbsoluteGaloisGroup_symm {F F' : Type*} [Field F] [Field F']
    (τ : F ≃+* F') (σ : AlgebraicClosure F ≃+* AlgebraicClosure F')
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F' _ (τ x)) :
    (conjAbsoluteGaloisGroup τ σ hσ).symm =
      conjAbsoluteGaloisGroup τ.symm σ.symm (symm_apply_algebraMap_of_compat hσ) :=
  algAutCongrContinuousMulEquiv_symm τ σ hσ

/-- The automorphism of `TopologicalAbelianization Gal(L/K)` induced by
`RingEquiv.algAutCongrContinuousMulEquiv` sends the class of `g` to the class of
`RingEquiv.algAutCongr e eL heL g`. -/
theorem RingEquiv.topologicalAbelianizationCongr_algAutCongrContinuousMulEquiv_mk
    {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
    (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (g : Gal(L/K)) :
    (algAutCongrContinuousMulEquiv e eL heL).topologicalAbelianizationCongr
        (g : TopologicalAbelianization Gal(L/K)) =
      (algAutCongr e eL heL g : TopologicalAbelianization Gal(L'/K')) :=
  (ContinuousMulEquiv.topologicalAbelianizationCongr_mk _ g).trans
    (congrArg QuotientGroup.mk (algAutCongrContinuousMulEquiv_apply e eL heL g))

/-- **Conjugation by an isomorphism of extensions is continuous for the Krull topologies.** For an
isomorphism `e : L ≃ₐ[K] L'` of field extensions of `K`, the isomorphism of Galois groups
`e.autCongr : σ ↦ e ∘ σ ∘ e⁻¹` is continuous. This is the case `K = K'` of
`RingEquiv.continuous_algAutCongr`; the extensions may be transcendental. -/
theorem AlgEquiv.continuous_autCongr {L' : Type*} [Field L'] [Algebra K L'] (e : L ≃ₐ[K] L') :
    Continuous e.autCongr := by
  rw [← RingEquiv.algAutCongr_refl_toRingEquiv e fun c ↦ by simp]
  exact RingEquiv.continuous_algAutCongr _ _ _

/-- A `K`-algebra automorphism `g : E ≃ₐ[K] E` that fixes `algebraMap F E (b i)` for every vector
of a `K`-basis `b` of `F` fixes `algebraMap F E y` for all `y : F`. -/
theorem AlgEquiv.eq_of_eq_on_basis {K F E ι : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (b : Module.Basis ι K F) (g : E ≃ₐ[K] E)
    (hg : ∀ i, g (algebraMap F E (b i)) = algebraMap F E (b i)) (y : F) :
    g (algebraMap F E y) = algebraMap F E y := by
  have h : g.toLinearMap.comp (IsScalarTower.toAlgHom K F E).toLinearMap =
      (IsScalarTower.toAlgHom K F E).toLinearMap := b.ext hg
  exact LinearMap.congr_fun h y

/-- **Finite subextensions are fixed near `1` in the Krull topology.** Given a finite-dimensional
extension `F / K` inside `E` (with `[IsScalarTower K F E]`) and a field `M` over which `E` is an
algebra such that `algebraMap F E` has integral image over `M`, automorphisms `σ : Gal(E/M)` in a
Krull neighbourhood of `1` fix `algebraMap F E` pointwise for every `g : Gal(E/K)` agreeing with
`σ` on `E`. -/
theorem AlgEquiv.eventually_fix_algebraMap_of_finite {M K F E : Type*} [Field M] [Field K]
    [Field F] [Field E] [Algebra M E] [Algebra K F] [FiniteDimensional K F]
    [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hint : ∀ y : F, IsIntegral M (algebraMap F E y)) :
    ∀ᶠ σ in nhds (1 : E ≃ₐ[M] E), ∀ (g : E ≃ₐ[K] E), (∀ x, g x = σ x) →
      ∀ y : F, g (algebraMap F E y) = algebraMap F E y := by
  let b := Module.finBasis K F
  let S : Set E := Set.range fun i ↦ algebraMap F E (b i)
  have : Finite S := (Set.finite_range _).to_subtype
  let F' : IntermediateField M E := IntermediateField.adjoin M S
  have : FiniteDimensional M F' :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hx
      exact hint (b i)
  refine Filter.mem_of_superset (F'.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun σ hσ g hg ↦
    AlgEquiv.eq_of_eq_on_basis b g fun i ↦ by
      rw [hg, (IntermediateField.mem_fixingSubgroup_iff F' σ).mp hσ _
        (IntermediateField.subset_adjoin M S ⟨i, rfl⟩)]

/-- **A homomorphism of Galois groups that is compatible with the actions is continuous.** Let `M`
and `H` be fields between `K` and `E`, where all extensions may be transcendental. If
`φ : Gal(E/M) →* Gal(H/K)` satisfies `φ σ x = σ x` in `E` for `x` in `H`, then `φ` is continuous for
the Krull topologies. -/
theorem MonoidHom.continuous_of_algebraMap_apply_eq {K M H E : Type*} [Field K] [Field M] [Field H]
    [Field E] [Algebra K M] [Algebra K H] [Algebra M E] [Algebra H E] [Algebra K E]
    [IsScalarTower K M E] [IsScalarTower K H E] (φ : Gal(E/M) →* Gal(H/K))
    (hφ : ∀ σ x, algebraMap H E (φ σ x) = σ (algebraMap H E x)) : Continuous φ := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff K H s).1 hs
  have : FiniteDimensional K F := hF
  have hev := AlgEquiv.eventually_fix_algebraMap_of_finite (M := M) (K := K) (F := F) (E := E)
    fun y ↦ ((IsIntegral.of_finite K y).map (IsScalarTower.toAlgHom K F E)).tower_top
  rw [Filter.mem_map]
  filter_upwards [hev] with σ hσ
  refine hFs ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦
    (algebraMap H E).injective ?_)
  rw [hφ]
  exact hσ (σ.restrictScalars K) (fun _ ↦ AlgEquiv.restrictScalars_apply ..) ⟨x, hx⟩

/-- **Restriction of scalars is continuous for the Krull topologies.** For any tower of fields
`E / L / K` (possibly transcendental), `AlgEquiv.restrictScalarsHom K : Gal(E/L) →* Gal(E/K)`
is continuous for the Krull topologies. -/
theorem AlgEquiv.continuous_restrictScalarsHom (K L E : Type*) [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E] :
    Continuous (AlgEquiv.restrictScalarsHom K : (E ≃ₐ[L] E) →* (E ≃ₐ[K] E)) :=
  MonoidHom.continuous_of_algebraMap_apply_eq _ fun σ x ↦ by simp

/-- **Restriction of scalars is a topological embedding over an algebraic extension.** For a tower
of fields `Ω / K / F` with `K` algebraic over `F`, the Krull topology of `Gal(Ω/K)` is induced by
that of `Gal(Ω/F)` along `AlgEquiv.restrictScalarsHom F`; `Ω` may be transcendental over `K`.

The algebraicity of `K/F` is needed: for `F = ℚ`, `K = ℚ(t)` and `Ω` an algebraic closure of `K`,
the finite subextensions of `Ω/ℚ` lie in the algebraic closure `A` of `ℚ` in `Ω`. Every
automorphism of `Ω` over `A(t)` lies in the subgroup of `Gal(Ω/K)` fixing any of them, and some
such automorphism moves `√t`, so the subgroup fixing `√t`, open in `Gal(Ω/K)`, is not open for the
topology induced from `Gal(Ω/ℚ)`. -/
theorem AlgEquiv.isEmbedding_restrictScalarsHom (F K Ω : Type*) [Field F] [Field K] [Field Ω]
    [Algebra F K] [Algebra K Ω] [Algebra F Ω] [IsScalarTower F K Ω] [Algebra.IsAlgebraic F K] :
    Topology.IsEmbedding (AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F)) := by
  refine ⟨IsTopologicalGroup.isInducing_iff_nhds_one.2 (le_antisymm
    ((continuous_restrictScalarsHom F K Ω).tendsto' 1 1 (map_one _)).le_comap fun s hs ↦ ?_),
    AlgEquiv.restrictScalarsHom_injective F⟩
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff K Ω s).1 hs
  have : FiniteDimensional K E := hE
  -- the elements of `E` are integral over `K`, hence over `F`
  have hev := AlgEquiv.eventually_fix_algebraMap_of_finite (M := F) (K := K) (F := E) (E := Ω)
    fun y ↦ isIntegral_trans (R := F) _
      ((IsIntegral.of_finite K y).map (IsScalarTower.toAlgHom K E Ω))
  refine Filter.mem_comap.2 ⟨_, hev, fun g hg ↦ hEs ?_⟩
  refine (IntermediateField.mem_fixingSubgroup_iff E g).2 fun x hx ↦ ?_
  simpa using hg g
    (fun z ↦ by rw [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.coe_restrictScalars]) ⟨x, hx⟩

/-- **Mathlib's `IntermediateField.fixingSubgroupEquiv` is a homeomorphism.** For an intermediate
field `E` of `Ω/F`, algebraic over `F`, the subgroup of `Gal(Ω/F)` fixing `E` is isomorphic
to `Gal(Ω/E)` as a topological group, for the subspace topology on the former and the Krull
topology on the latter. -/
def IntermediateField.fixingSubgroupContinuousMulEquiv {F Ω : Type*} [Field F] [Field Ω]
    [Algebra F Ω] (E : IntermediateField F Ω) [Algebra.IsAlgebraic F E] :
    E.fixingSubgroup ≃ₜ* Gal(Ω/E) where
  toMulEquiv := E.fixingSubgroupEquiv
  continuous_toFun := (AlgEquiv.isEmbedding_restrictScalarsHom F E Ω).continuous_iff.2 <| by
    convert continuous_subtypeVal using 1
    exact funext E.restrictScalars_fixingSubgroupEquiv
  continuous_invFun := ((AlgEquiv.continuous_restrictScalarsHom F E Ω).subtype_mk
    E.restrictScalars_mem_fixingSubgroup).congr
    fun σ ↦ Subtype.ext (E.coe_fixingSubgroupEquiv_symm σ).symm

/-- `IntermediateField.fixingSubgroupContinuousMulEquiv E` is
`IntermediateField.fixingSubgroupEquiv E`. -/
@[simp]
theorem IntermediateField.coe_fixingSubgroupContinuousMulEquiv {F Ω : Type*} [Field F] [Field Ω]
    [Algebra F Ω] (E : IntermediateField F Ω) [Algebra.IsAlgebraic F E] :
    ⇑E.fixingSubgroupContinuousMulEquiv = E.fixingSubgroupEquiv :=
  (rfl)

/-- The inverse of `IntermediateField.fixingSubgroupContinuousMulEquiv E` is the inverse of
`IntermediateField.fixingSubgroupEquiv E`. -/
@[simp]
theorem IntermediateField.coe_fixingSubgroupContinuousMulEquiv_symm {F Ω : Type*} [Field F]
    [Field Ω] [Algebra F Ω] (E : IntermediateField F Ω) [Algebra.IsAlgebraic F E] :
    ⇑E.fixingSubgroupContinuousMulEquiv.symm = E.fixingSubgroupEquiv.symm :=
  (rfl)

/-- **Galois groups of isomorphic extensions are isomorphic topological groups.** An isomorphism
`e : L ≃ₐ[K] L'` of field extensions of `K` conjugates `Gal(L/K)` onto `Gal(L'/K)`,
`σ ↦ e ∘ σ ∘ e⁻¹`, and this is a homeomorphism for the Krull topologies
(`AlgEquiv.continuous_autCongr`). It is `AlgEquiv.autCongr` with its continuity recorded. -/
def AlgEquiv.autCongrContinuousMulEquiv {L' : Type*} [Field L'] [Algebra K L']
    (e : L ≃ₐ[K] L') : Gal(L/K) ≃ₜ* Gal(L'/K) where
  toMulEquiv := e.autCongr
  continuous_toFun := e.continuous_autCongr
  continuous_invFun := e.symm.continuous_autCongr

/-- `e.autCongrContinuousMulEquiv` sends `σ` to its conjugate `e.autCongr σ`. -/
@[simp]
theorem AlgEquiv.autCongrContinuousMulEquiv_apply {L' : Type*} [Field L'] [Algebra K L']
    (e : L ≃ₐ[K] L') (σ : Gal(L/K)) : e.autCongrContinuousMulEquiv σ = e.autCongr σ :=
  (rfl)

/-- The inverse of conjugation by `e` is conjugation by `e⁻¹`. -/
@[simp]
theorem AlgEquiv.autCongrContinuousMulEquiv_symm {L' : Type*} [Field L'] [Algebra K L']
    (e : L ≃ₐ[K] L') : e.autCongrContinuousMulEquiv.symm = e.symm.autCongrContinuousMulEquiv :=
  (rfl)

namespace TauCeti

/-- The Galois group of an algebraic extension acts continuously on its discrete units. -/
theorem continuousSMul_units_of_isIntegral [Algebra.IsIntegral K L] [TopologicalSpace Lˣ]
    [DiscreteTopology Lˣ] : ContinuousSMul Gal(L/K) Lˣ :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦
    x.stabilizer_isOpen_of_isIntegral (Algebra.IsIntegral.isIntegral _)

/-- **`L` is a discrete `Gal(L/K)`-module for an algebraic extension `L/K`**: every element of `L`
is integral over `K`, so its stabilizer is open for the Krull topology. -/
instance continuousSMul_forcedDiscrete [Algebra.IsIntegral K L] :
    ContinuousSMul Gal(L/K) (ForcedDiscrete L) :=
  (ForcedDiscrete.continuousSMul_iff L).2 stabilizer_isOpen_of_isIntegral

end TauCeti
