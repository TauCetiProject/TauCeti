/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.RepresentationTheory.Coinduced.Level
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Algebraic modular forms on a hermitian space with an adelic frame

Let `E` be a CM field, `V = (J, x)` a hermitian space with an adelic frame of signs `s`
(`TauCeti.FramedHermitianSpace`), `G_f` the finite adelic unitary group, `G_∞(s)` the archimedean
one and `G(s) = G_∞(s) × G_f`. Let `ρ` be a representation of `G_∞(s)` on a module `W` over a
commutative semiring `A`. The group `U(J)(E⁺)` of rational points acts on `W` through
`γ ↦ ρ((x⁻¹ γ x)_∞)`, the **coefficient representation**
(`TauCeti.FramedHermitianSpace.coefficientRep`).

An **algebraic modular form** of coefficients `ρ` on `V` is a function `φ : G_f → W` with
`φ(γ_f g) = ρ(γ_∞) φ(g)` for every rational point `γ ∈ Γ_V`, with components `γ_∞` and `γ_f`, and
every `g ∈ G_f`, whose stabilizer under right translation is open. The functions satisfying the
first condition form Mathlib's representation `Representation.coind` of `G_f` coinduced from the
coefficient representation along `γ ↦ (x⁻¹ γ x)_f`, on which `G_f` acts by right translation, and
the algebraic modular forms are its smooth vectors
(`TauCeti.FramedHermitianSpace.algebraicModularForms`). For a subgroup `K` of `G_f` and a
character `χ` of `K`, the forms of level `(K, χ)` are those with `φ(g k) = χ(k) φ(g)`.

For a definite space (`s = (1, …, 1)`), `G_∞(s) = U(n)^Φ` is compact, and with `ρ` the algebraic
representation of a weight `(κ, e)` read through the conjugate embeddings, these are the
algebraic modular forms of Gross: at a fixed level `K`, the functions of Gross's rational model
`F(γ g) = ρ(γ) F(g)`, `F(g k) = F(g)`, for the unitary group of `(E^n, h_J)` over `E⁺`. The
definitions here make sense for every sign vector and every coefficient representation.

For a linear form `L` on `W`, the function `φ_L(z, g) = L(ρ(z)⁻¹ φ(g))` on `G(s)`
(`Representation.adelicFunction`) is left invariant under `Γ_V`, right invariant
under the stabilizer of `φ`, and continuous when `φ` is a form and the matrix coefficients
`z ↦ L(ρ(z) w)` are continuous. It recovers `L(φ(g))` through `φ_L(1, g) = L(φ(g))`, so the
`φ_L` for all `L` determine `φ` when `W` is projective. This is how algebraic modular forms are
compared with automorphic functions on `G(s)`.

## Main definitions

* `TauCeti.FramedHermitianSpace.coefficientRep V ρ`: the representation `γ ↦ ρ((x⁻¹ γ x)_∞)` of
  `U(J)(E⁺)`, and `TauCeti.FramedHermitianSpace.coefficientRepMap V f`, an intertwining map of
  representations of `G_∞(s)` as a map of coefficient representations.
* `TauCeti.FramedHermitianSpace.algebraicModularForms V ρ`: the algebraic modular forms, the
  subrepresentation of smooth vectors of the coinduced representation of `G_f`, and
  `TauCeti.FramedHermitianSpace.algebraicModularFormsMap V f`: `φ ↦ f ∘ φ` on algebraic modular
  forms, for an intertwining map `f`.
* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevel V ρ K χ`: the forms of level
  `(K, χ)`.
* `Representation.adelicFunction ρ L`: the linear map `φ ↦ φ_L`.
* `TauCeti.FramedHermitianSpace.classRationalPart`, `TauCeti.FramedHermitianSpace.classLevelPart`:
  for a level subgroup `J` of `G_f` (the variable `J` of the code, not the hermitian form of `V`)
  and representatives `c` of the classes `Γ_{V,f} \ G_f / J`, a chosen factorisation
  `g = γ_f · c(y) · η` of a point `g` of class `y`, with `γ` rational and `η ∈ J`.

## Main results

* `TauCeti.FramedHermitianSpace.mem_coindV_finiteRationalEmbedding_iff`: the coinduced functions
  are the `φ` with `φ(γ_f g) = ρ(γ_∞) φ(g)` for `γ ∈ Γ_V`.
* `TauCeti.FramedHermitianSpace.mem_algebraicModularForms_iff`: a coinduced function is a form
  exactly when it is invariant under right translation by an open subgroup of `G_f`, and
  `TauCeti.FramedHermitianSpace.mem_algebraicModularForms_iff_exists_isUnitaryLevel`: exactly when
  it has some level `K ⊆ K₀` with trivial character.
* `TauCeti.FramedHermitianSpace.algebraicModularForms_le_comap_of_commute`: an operator commuting
  with right translation by an open subgroup keeps the algebraic modular forms.
* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevel_le_algebraicModularForms`,
  `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevel_le_weightSpace`: the forms of level
  `(K, χ)` are algebraic modular forms, and lie in the `χ`-weight space of `K`.
* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevel_eq_weightSpace`: for an open `K`
  and a character `χ` of `K` with open kernel, the forms of level `(K, χ)` are all the coinduced
  functions of the level, and
  `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevel_one_of_isOpen`: in particular, for
  `χ = 1`, the forms of level `(K, 1)` are all the `K`-invariant coinduced functions.
* `TauCeti.FramedHermitianSpace.isOfFinOrder_apply_of_mem_algebraicModularFormsOfLevel`: the
  character of a compact level that carries a nonzero form takes values of finite order.
* `Representation.adelicFunction_rationalPoint_mul`, `Representation.adelicFunction_mul_ofFinite`,
  `Representation.adelicFunction_mul_ofInfinite`, `Representation.continuous_adelicFunction`,
  `Representation.forall_adelicFunction_eq_iff`: the properties of `φ_L`.
* `TauCeti.FramedHermitianSpace.isAutomorphicFunction_adelicFunction`: for an algebraic modular
  form `φ`, the function `φ_L` is automorphic when the matrix coefficients `z ↦ L(ρ(z) w)` are
  continuous.
* `TauCeti.FramedHermitianSpace.apply_eq_coefficientRep_classRationalPart`: for a level
  subgroup `J` of `G_f`, as above, a form of level `(J, 1)` satisfies `φ(g) = ρ(γ_∞) φ(c(y))`.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93, §§2, 4.

## Attribution

The objects defined here, the coefficient representation, the algebraic modular forms with their
action of `G_f`, and the function `φ_L`, follow `New.Space.weightRep`, `New.AlgForm`,
`New.algFormRep` and `New.ofAlgForm` in `src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean`
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); their
formalization here, through coinduced representations and their smooth vectors, is independent of
that code. `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevel_eq_weightSpace` is adapted
from `New.mem_smoothFunctions_of_eigen` in `src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean`
of the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descending from grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open Matrix NumberField Representation Topology

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)

/-! ### The coefficient representation -/

/-- The **coefficient representation** of a space `V = (J, x)` with an adelic frame and a
representation `ρ` of `G_∞(s)`: the representation `γ ↦ ρ((x⁻¹ γ x)_∞)` of the rational points
`U(J)(E⁺)`, through the archimedean rational embedding. -/
def coefficientRep : Representation A (unitaryGroupOf V.gram) W :=
  ρ.comp V.infiniteRationalEmbedding

/-- The coefficient representation is the restriction of `ρ` along the archimedean rational
embedding. -/
theorem coefficientRep_def : V.coefficientRep ρ = ρ.comp V.infiniteRationalEmbedding :=
  (rfl)

/-- The coefficient representation is `γ ↦ ρ((x⁻¹ γ x)_∞)`. -/
@[simp]
theorem coefficientRep_apply (γ : unitaryGroupOf V.gram) :
    V.coefficientRep ρ γ = ρ (V.infiniteRationalEmbedding γ) :=
  (rfl)

variable {ρ} in
/-- An intertwining map of representations of `G_∞(s)` intertwines the coefficient
representations: its restriction along the archimedean rational embedding. -/
def coefficientRepMap {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (infiniteAdelicUnitaryGroup E s) W'} (f : ρ.IntertwiningMap ρ') :
    (V.coefficientRep ρ).IntertwiningMap (V.coefficientRep ρ') :=
  f.res V.infiniteRationalEmbedding

variable {ρ} in
/-- The map of coefficient representations is the given map on vectors. -/
@[simp]
theorem coefficientRepMap_apply {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (infiniteAdelicUnitaryGroup E s) W'} (f : ρ.IntertwiningMap ρ') (w : W) :
    V.coefficientRepMap f w = f w :=
  congrFun (IntertwiningMap.coe_res f V.infiniteRationalEmbedding) w

/-- The identity of `ρ` is the identity of the coefficient representation. -/
@[simp]
theorem coefficientRepMap_id : V.coefficientRepMap (.id ρ) = .id (V.coefficientRep ρ) :=
  IntertwiningMap.res_id V.infiniteRationalEmbedding

variable {ρ} in
/-- Passing to coefficient representations is compatible with composition. -/
theorem coefficientRepMap_comp {W' W'' : Type*} [AddCommMonoid W'] [Module A W']
    [AddCommMonoid W''] [Module A W''] {ρ' : Representation A (infiniteAdelicUnitaryGroup E s) W'}
    {ρ'' : Representation A (infiniteAdelicUnitaryGroup E s) W''} (g : ρ'.IntertwiningMap ρ'')
    (f : ρ.IntertwiningMap ρ') :
    V.coefficientRepMap (g.comp f) = (V.coefficientRepMap g).comp (V.coefficientRepMap f) :=
  IntertwiningMap.res_comp g f V.infiniteRationalEmbedding

/-- **The coinduced functions.** A function `φ : G_f → W` lies in the representation coinduced
from the coefficient representation along `γ ↦ (x⁻¹ γ x)_f` exactly when
`φ(γ_f g) = ρ(γ_∞) φ(g)` for every rational point `γ ∈ Γ_V` and every `g ∈ G_f`. -/
theorem mem_coindV_finiteRationalEmbedding_iff {φ : finiteAdelicUnitaryGroup E ι → W} :
    φ ∈ coindV V.finiteRationalEmbedding (V.coefficientRep ρ) ↔
      ∀ γ ∈ V.rationalPoints, ∀ g, φ (adelicUnitaryGroup.finitePart E s γ * g) =
        ρ (adelicUnitaryGroup.infinitePart E s γ) (φ g) := by
  simp only [mem_coindV, coefficientRep_apply, rationalPoints_def, MonoidHom.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, finitePart_rationalEmbedding,
    infinitePart_rationalEmbedding]

/-! ### Algebraic modular forms -/

/-- The **algebraic modular forms** of coefficients `ρ` on a space `V` with an adelic frame: the
functions `φ : G_f → W` with `φ(γ_f g) = ρ(γ_∞) φ(g)` for every rational point `γ ∈ Γ_V`
(`mem_coindV_finiteRationalEmbedding_iff`), whose stabilizer under right translation is open
(`mem_algebraicModularForms_iff`). They are the smooth vectors of the representation of `G_f`
coinduced from the coefficient representation along `γ ↦ (x⁻¹ γ x)_f`, a subrepresentation for the
action of `G_f` by right translation. -/
def algebraicModularForms :
    Subrepresentation (coind V.finiteRationalEmbedding (V.coefficientRep ρ)) :=
  (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).smoothVectors

/-- The algebraic modular forms are the smooth vectors of the coinduced representation. -/
theorem algebraicModularForms_def :
    V.algebraicModularForms ρ =
      (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).smoothVectors :=
  (rfl)

variable {ρ} in
/-- **Algebraic modular forms along a map of coefficients**: postcomposition `φ ↦ f ∘ φ`, the map
`Representation.coindMap` of coinduced representations on the smooth vectors. -/
def algebraicModularFormsMap {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (infiniteAdelicUnitaryGroup E s) W'} (f : ρ.IntertwiningMap ρ') :
    (V.algebraicModularForms ρ).toRepresentation.IntertwiningMap
      (V.algebraicModularForms ρ').toRepresentation :=
  (coindMap V.finiteRationalEmbedding (V.coefficientRepMap f)).restrictSmoothVectors

variable {ρ} in
/-- As a coinduced function, the image of a form `φ` is `coindMap` of `φ`. -/
theorem algebraicModularFormsMap_apply_val {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (infiniteAdelicUnitaryGroup E s) W'} (f : ρ.IntertwiningMap ρ')
    (φ : (V.algebraicModularForms ρ).toSubmodule) :
    (V.algebraicModularFormsMap f φ).val =
      coindMap V.finiteRationalEmbedding (V.coefficientRepMap f) φ.val :=
  IntertwiningMap.coe_restrictSmoothVectors_apply _ φ

/-- A coinduced function is an algebraic modular form exactly when the right-translation stabilizer
`{u | ∀ g, φ(g u) = φ(g)}` of its underlying function is open. -/
theorem mem_algebraicModularForms_iff_isOpen
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    φ ∈ V.algebraicModularForms ρ ↔
      IsOpen (rightTranslationStabilizer φ.val : Set (finiteAdelicUnitaryGroup E ι)) := by
  rw [algebraicModularForms, mem_smoothVectors_iff, stabilizer_coind_eq]

/-- A coinduced function is an algebraic modular form exactly when it is invariant under right
translation by some open subgroup of `G_f`. -/
theorem mem_algebraicModularForms_iff
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    φ ∈ V.algebraicModularForms ρ ↔
      ∃ U : OpenSubgroup (finiteAdelicUnitaryGroup E ι), ∀ u ∈ U, ∀ g, φ.val (g * u) = φ.val g := by
  rw [algebraicModularForms, mem_smoothVectors_iff_exists_openSubgroup]
  simp only [stabilizer_coind_eq]
  exact exists_congr fun U ↦ ⟨fun h u hu ↦ mem_rightTranslationStabilizer.1 (h hu),
    fun h u hu ↦ mem_rightTranslationStabilizer.2 (h u hu)⟩

/-- An operator on coinduced functions that commutes with right translation by an open subgroup
keeps the algebraic modular forms. -/
theorem algebraicModularForms_le_comap_of_commute
    {T : Module.End A (coindV V.finiteRationalEmbedding (V.coefficientRep ρ))}
    (L : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hT : ∀ u ∈ L, Commute (coind V.finiteRationalEmbedding (V.coefficientRep ρ) u) T) :
    (V.algebraicModularForms ρ).toSubmodule ≤ (V.algebraicModularForms ρ).toSubmodule.comap T := by
  intro f hf
  obtain ⟨U, hU⟩ := (V.mem_algebraicModularForms_iff ρ).1 hf
  refine (V.mem_algebraicModularForms_iff ρ).2 ⟨U ⊓ L, fun u hu g ↦ ?_⟩
  have hfix : coind V.finiteRationalEmbedding (V.coefficientRep ρ) u f = f :=
    Subtype.ext (funext fun x ↦ by rw [coe_coind_apply]; exact hU u (OpenSubgroup.mem_inf.1 hu).1 x)
  have h := LinearMap.congr_fun (hT u (OpenSubgroup.mem_inf.1 hu).2).eq f
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hfix] at h
  rw [← coe_coind_apply, h]

/-- **Algebraic modular forms are locally constant** functions on `G_f`. -/
theorem isLocallyConstant_val_of_mem_algebraicModularForms
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularForms ρ) : IsLocallyConstant φ.val :=
  isLocallyConstant_of_isOpen_rightTranslationStabilizer <|
    (V.mem_algebraicModularForms_iff_isOpen ρ).1 hφ

/-! ### Forms of a level -/

/-- The **algebraic modular forms of level `(K, χ)`**, for a subgroup `K` of `G_f` and a character
`χ` of `K`: the forms with `φ(g k) = χ(k) φ(g)` for `k ∈ K` and `g ∈ G_f`
(`mem_algebraicModularFormsOfLevel_iff`), the forms in the `χ`-weight space of the restriction to
`K` of the coinduced representation. -/
def algebraicModularFormsOfLevel (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* A) :
    Submodule A (coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) :=
  (V.algebraicModularForms ρ).toSubmodule ⊓
    weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp K.subtype) χ

/-- A coinduced function is a form of level `(K, χ)` exactly when it is an algebraic modular form
with `φ(g k) = χ(k) φ(g)` for `k ∈ K` and `g ∈ G_f`. -/
theorem mem_algebraicModularFormsOfLevel_iff {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {χ : K →* A} {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    φ ∈ V.algebraicModularFormsOfLevel ρ K χ ↔
      φ ∈ V.algebraicModularForms ρ ∧ ∀ (k : K) g, φ.val (g * k) = χ k • φ.val g := by
  simp only [algebraicModularFormsOfLevel, Submodule.mem_inf, Subrepresentation.mem_toSubmodule,
    mem_weightSpace_coind_comp_subtype_iff]

/-- **The character of a compact level that carries a nonzero form has finite order at every
point.** If `K` is compact and `φ` is a form of level `(K, χ)` with `φ(g) ≠ 0` for some `g`, then
`χ(k)` has finite order for every `k ∈ K`: the stabilizer of `φ` is open, so it contains a power of
`k`. -/
theorem isOfFinOrder_apply_of_mem_algebraicModularFormsOfLevel {R M : Type*} [CommRing R]
    [IsCancelMulZero R] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    {ρ : Representation R (infiniteAdelicUnitaryGroup E s) M}
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) {χ : K →* R}
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ K χ) {g : finiteAdelicUnitaryGroup E ι}
    (hg : φ.val g ≠ 0) (k : K) : IsOfFinOrder (χ k) := by
  rw [mem_algebraicModularFormsOfLevel_iff] at hφ
  have := Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact
    ((V.mem_algebraicModularForms_iff_isOpen ρ).1 hφ.1) hK
  have h_index : ((rightTranslationStabilizer φ.val).subgroupOf K).index ≠ 0 :=
    Subgroup.relIndex_ne_zero
  obtain ⟨m, hm, -, hkm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h_index k
  have h := hφ.2 (k ^ m) g
  rw [mem_rightTranslationStabilizer.1 (Subgroup.mem_subgroupOf.1 hkm) g, map_pow] at h
  exact isOfFinOrder_iff_pow_eq_one.2
    ⟨m, hm, smul_left_injective R hg (h.symm.trans (one_smul R _).symm)⟩

/-- A character level is the intersection of the smooth vectors with the ambient character
weight space. -/
theorem algebraicModularFormsOfLevel_def {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {χ : K →* A} :
    V.algebraicModularFormsOfLevel ρ K χ = (V.algebraicModularForms ρ).toSubmodule ⊓
      weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp K.subtype) χ := by
  ext φ
  simp only [mem_algebraicModularFormsOfLevel_iff, Submodule.mem_inf,
    Subrepresentation.mem_toSubmodule, mem_weightSpace_coind_comp_subtype_iff]

/-- The forms of level `(K, χ)` are algebraic modular forms. -/
theorem algebraicModularFormsOfLevel_le_algebraicModularForms
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (χ : K →* A) :
    V.algebraicModularFormsOfLevel ρ K χ ≤ (V.algebraicModularForms ρ).toSubmodule := by
  rw [algebraicModularFormsOfLevel_def]
  exact inf_le_left

/-- The forms of level `(K, χ)` lie in the `χ`-weight space of `K`. -/
theorem algebraicModularFormsOfLevel_le_weightSpace {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (χ : K →* A) :
    V.algebraicModularFormsOfLevel ρ K χ ≤
      weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp K.subtype) χ := by
  rw [algebraicModularFormsOfLevel_def]
  exact inf_le_right

/-- Algebraic modular forms at the same character level are determined by their values at any
family of representatives of the finite rational double cosets. The class set need not be
finite for this extensionality statement. -/
theorem algebraicModularFormsOfLevel_ext
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} {χ : K →* A}
    (c : DoubleCoset.Quotient (V.finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E ι)) (K : Set _) → finiteAdelicUnitaryGroup E ι)
    (hc : ∀ q : DoubleCoset.Quotient (V.finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E ι)) (K : Set _),
      DoubleCoset.mk V.finiteRationalPoints K (c q) = q)
    {f g : V.algebraicModularFormsOfLevel ρ K χ}
    (hfg : ∀ q, f.val.val (c q) = g.val.val (c q)) : f = g := by
  -- Rewrite the class set before introducing its dependent family of representatives.
  revert c
  rw [finiteRationalPoints_def]
  intro c hc hfg
  have hf := (V.mem_algebraicModularFormsOfLevel_iff ρ).mp f.property
  have hg := (V.mem_algebraicModularFormsOfLevel_iff ρ).mp g.property
  have h := weightSpace_coind_ext (V.coefficientRep ρ) V.finiteRationalEmbedding χ c hc
    (f := ⟨f.val, mem_weightSpace_coind_comp_subtype_iff.mpr hf.2⟩)
    (g := ⟨g.val, mem_weightSpace_coind_comp_subtype_iff.mpr hg.2⟩) hfg
  exact Subtype.ext (congrArg
    (fun u : weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp
      K.subtype) χ ↦ u.val) h)

/-- **Forms of an open level with a character of open kernel.** For an open subgroup `K` of
`G_f` and a character `χ` of `K` with open kernel, the forms of level `(K, χ)` are all the
coinduced functions with `φ(g k) = χ(k) φ(g)`: these are automatically smooth. -/
theorem algebraicModularFormsOfLevel_eq_weightSpace {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {χ : K →* A} (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hχ : IsOpen (χ.ker : Set K)) :
    V.algebraicModularFormsOfLevel ρ K χ =
      weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp K.subtype) χ := by
  have hopen : IsOpen (χ.ker.map K.subtype : Set (finiteAdelicUnitaryGroup E ι)) :=
    Subgroup.isOpen_map_subtype hK hχ
  rw [algebraicModularFormsOfLevel_def]
  refine inf_eq_right.2 fun φ hφ ↦ (V.mem_algebraicModularForms_iff ρ).2
    ⟨⟨χ.ker.map K.subtype, hopen⟩, fun u hu g ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hu
  simpa only [Subgroup.coe_subtype, MonoidHom.mem_ker.1 hk, one_smul] using
    mem_weightSpace_coind_comp_subtype_iff.1 hφ k g

/-- **Forms of an open level.** For an open subgroup `K` of `G_f`, the forms of level `(K, 1)` are
all the coinduced functions invariant under right translation by `K`: these are automatically
smooth. -/
theorem algebraicModularFormsOfLevel_one_of_isOpen {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι))) :
    V.algebraicModularFormsOfLevel ρ K 1 =
      weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp K.subtype) 1 :=
  V.algebraicModularFormsOfLevel_eq_weightSpace ρ hK (by
    rw [MonoidHom.ker_one, Subgroup.coe_top]
    exact isOpen_univ)

/-- A coinduced function lies in the algebraic modular forms of trivial character at an open
level `K` exactly when it is invariant under right translation by `K`. -/
theorem mem_algebraicModularFormsOfLevel_one_iff_of_isOpen
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    φ ∈ V.algebraicModularFormsOfLevel ρ K 1 ↔ ∀ (u : K) g, φ.val (g * u) = φ.val g := by
  rw [V.algebraicModularFormsOfLevel_one_of_isOpen ρ hK, mem_weightSpace_coind_comp_subtype_iff]
  simp only [one_apply, one_smul]

/-- Forms of level `(K, χ)` are forms of level `(K', χ|_{K'})` for every `K' ≤ K`. -/
theorem algebraicModularFormsOfLevel_mono {K K' : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : K' ≤ K) (χ : K →* A) :
    V.algebraicModularFormsOfLevel ρ K χ ≤
      V.algebraicModularFormsOfLevel ρ K' (χ.comp (Subgroup.inclusion hK)) := fun φ hφ ↦ by
  rw [mem_algebraicModularFormsOfLevel_iff] at hφ ⊢
  exact ⟨hφ.1, fun k g ↦ hφ.2 (Subgroup.inclusion hK k) g⟩

/-- **Every algebraic modular form has a level.** A coinduced function is an algebraic modular form
exactly when it is a form of level `(K, 1)` for some level `K`, an open subgroup of
`K₀ = G_f ∩ GL_n(Ô)`. -/
theorem mem_algebraicModularForms_iff_exists_isUnitaryLevel
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    φ ∈ V.algebraicModularForms ρ ↔
      ∃ K, IsUnitaryLevel K ∧ φ ∈ V.algebraicModularFormsOfLevel ρ K 1 := by
  refine ⟨fun hφ ↦ ?_, fun ⟨K, _, hK⟩ ↦ ((V.mem_algebraicModularFormsOfLevel_iff ρ).1 hK).1⟩
  obtain ⟨U, hU⟩ := (V.mem_algebraicModularForms_iff ρ).1 hφ
  have hK : IsUnitaryLevel (U ⊓ integralAdelicUnitaryGroup E ι) :=
    ⟨inf_le_right, U.isOpen.inter (isOpen_integralAdelicUnitaryGroup E ι)⟩
  refine ⟨_, hK, (V.mem_algebraicModularFormsOfLevel_iff ρ).2 ⟨hφ, fun k g ↦ ?_⟩⟩
  simpa using hU k (Subgroup.mem_inf.1 k.property).1 g

/-! ### The factorisation of a point through its class representative -/

section Class

variable (J : Subgroup (finiteAdelicUnitaryGroup E ι))
  {c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    (J : Set (finiteAdelicUnitaryGroup E ι)) → finiteAdelicUnitaryGroup E ι}
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)

include hc in
/-- A point is `γ_f · c(y) · η` for some rational `γ` and `η ∈ J`, where `y` is the class of the
point: `Subgroup.exists_eq_mul_doubleCosetRep_mul`, with the left factor lifted to the rational
points through `finiteRationalPoints_def`. -/
private theorem exists_eq_finiteRationalEmbedding_mul_rep_mul (g : finiteAdelicUnitaryGroup E ι) :
    ∃ p : unitaryGroupOf V.gram × J,
      g = V.finiteRationalEmbedding p.1 * c (DoubleCoset.mk V.finiteRationalPoints J g) * p.2 := by
  obtain ⟨⟨⟨_, hγ⟩, k⟩, hg⟩ := V.finiteRationalPoints.exists_eq_mul_doubleCosetRep_mul hc g
  rw [finiteRationalPoints_def] at hγ
  obtain ⟨γ, rfl⟩ := hγ
  exact ⟨(γ, k), hg⟩

/-- A chosen **rational part** `γ` of a point `g = γ_f · c(y) · η`, where `y` is the class of `g`,
`c(y)` its representative and `η ∈ J`. The factorisation is not unique, so only
`finiteRationalEmbedding_classRationalPart_mul_rep_mul` should be relied on. -/
def classRationalPart (g : finiteAdelicUnitaryGroup E ι) : unitaryGroupOf V.gram :=
  (V.exists_eq_finiteRationalEmbedding_mul_rep_mul J hc g).choose.1

/-- A chosen **level part** `η ∈ J` of a point `g = γ_f · c(y) · η`, where `y` is the class of
`g` and `c(y)` its representative, matching `classRationalPart`. The factorisation is not unique,
so only `finiteRationalEmbedding_classRationalPart_mul_rep_mul` should be relied on. -/
def classLevelPart (g : finiteAdelicUnitaryGroup E ι) : J :=
  (V.exists_eq_finiteRationalEmbedding_mul_rep_mul J hc g).choose.2

/-- A point is its rational part, times the representative of its class, times its level part. -/
theorem finiteRationalEmbedding_classRationalPart_mul_rep_mul (g : finiteAdelicUnitaryGroup E ι) :
    V.finiteRationalEmbedding (V.classRationalPart J hc g) *
        c (DoubleCoset.mk V.finiteRationalPoints J g) * V.classLevelPart J hc g = g :=
  (V.exists_eq_finiteRationalEmbedding_mul_rep_mul J hc g).choose_spec.symm

/-- **A form at a point** is its value at the representative of the class of the point, acted on
by the rational part: `φ(g) = ρ(γ_∞) φ(c(y))` for `g = γ_f · c(y) · η` and `φ` of level `(J, 1)`,
that is `J`-invariant with trivial character. -/
theorem apply_eq_coefficientRep_classRationalPart
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ J 1) (g : finiteAdelicUnitaryGroup E ι) :
    φ.val g = V.coefficientRep ρ (V.classRationalPart J hc g)
      (φ.val (c (DoubleCoset.mk V.finiteRationalPoints J g))) := by
  conv_lhs => rw [← V.finiteRationalEmbedding_classRationalPart_mul_rep_mul J hc g]
  rw [((V.mem_algebraicModularFormsOfLevel_iff ρ).mp hφ).2, one_apply, one_smul]
  exact mem_coindV.mp φ.property _ _

end Class

end FramedHermitianSpace

end TauCeti

/-! ### The adelic function of a form -/

namespace Representation

open TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)

/-- For a linear form `L` on `W`, the linear map `φ ↦ φ_L` from functions `φ : G_f → W` to functions
on `G(s)`, `φ_L(g) = L(ρ(g_∞)⁻¹ φ(g_f))`. For an algebraic modular form `φ`, `φ_L` is left invariant
under the rational points (`adelicFunction_rationalPoint_mul`) and right invariant under the
stabilizer of `φ` (`adelicFunction_mul_ofFinite`). -/
def adelicFunction (L : W →ₗ[A] A) :
    (finiteAdelicUnitaryGroup E ι → W) →ₗ[A] adelicUnitaryGroup E s → A :=
  LinearMap.pi fun g ↦ L ∘ₗ ρ (adelicUnitaryGroup.infinitePart E s g)⁻¹ ∘ₗ
    LinearMap.proj (adelicUnitaryGroup.finitePart E s g)

/-- `φ_L(g) = L(ρ(g_∞)⁻¹ φ(g_f))`. -/
@[simp]
theorem adelicFunction_apply (L : W →ₗ[A] A) (φ : finiteAdelicUnitaryGroup E ι → W)
    (g : adelicUnitaryGroup E s) :
    adelicFunction ρ L φ g =
      L (ρ (adelicUnitaryGroup.infinitePart E s g)⁻¹ (φ (adelicUnitaryGroup.finitePart E s g))) :=
  (rfl)

/-- On the finite adelic points, `φ_L(1, g) = L(φ(g))`. -/
theorem adelicFunction_ofFinite (L : W →ₗ[A] A) (φ : finiteAdelicUnitaryGroup E ι → W)
    (g : finiteAdelicUnitaryGroup E ι) :
    adelicFunction ρ L φ (adelicUnitaryGroup.ofFinite E s g) = L (φ g) := by
  simp

/-- **`φ_L` is invariant under the rational points**: `φ_L(γ g) = φ_L(g)` for `γ ∈ Γ_V`, when `φ`
satisfies `φ(γ_f g) = ρ(γ_∞) φ(g)`. -/
theorem adelicFunction_rationalPoint_mul (L : W →ₗ[A] A)
    {V : FramedHermitianSpace E s} {φ : finiteAdelicUnitaryGroup E ι → W}
    (hφ : φ ∈ coindV V.finiteRationalEmbedding (V.coefficientRep ρ))
    {γ : adelicUnitaryGroup E s} (hγ : γ ∈ V.rationalPoints) (g : adelicUnitaryGroup E s) :
    adelicFunction ρ L φ (γ * g) = adelicFunction ρ L φ g := by
  simp [(V.mem_coindV_finiteRationalEmbedding_iff ρ).1 hφ γ hγ, map_mul, _root_.mul_inv_rev]

/-- Right translation by `(1, u)` on `φ_L` is right translation by `u` on `φ`:
`φ_L(g (1, u)) = ψ_L(g)` for `ψ(h) = φ(h u)`. -/
theorem adelicFunction_mul_ofFinite (L : W →ₗ[A] A) (φ : finiteAdelicUnitaryGroup E ι → W)
    (g : adelicUnitaryGroup E s) (u : finiteAdelicUnitaryGroup E ι) :
    adelicFunction ρ L φ (g * adelicUnitaryGroup.ofFinite E s u) =
      adelicFunction ρ L (fun h ↦ φ (h * u)) g := by
  simp

/-- Right translation by `(z, 1)` on `φ_L` replaces `L` by `L ∘ ρ(z)⁻¹`:
`φ_L(g (z, 1)) = φ_{L ∘ ρ(z)⁻¹}(g)`. -/
theorem adelicFunction_mul_ofInfinite (L : W →ₗ[A] A) (φ : finiteAdelicUnitaryGroup E ι → W)
    (g : adelicUnitaryGroup E s) (z : infiniteAdelicUnitaryGroup E s) :
    adelicFunction ρ L φ (g * adelicUnitaryGroup.ofInfinite E s z) =
      adelicFunction ρ (L ∘ₗ ρ z⁻¹) φ g := by
  simp [_root_.mul_inv_rev, map_mul]

/-- **`φ_L` is continuous** when `φ` is locally constant (for instance an algebraic modular form,
`TauCeti.FramedHermitianSpace.isLocallyConstant_val_of_mem_algebraicModularForms`) and the matrix
coefficients `z ↦ L(ρ(z) w)` of `ρ` are continuous on `G_∞(s)`. -/
theorem continuous_adelicFunction [TopologicalSpace A] (L : W →ₗ[A] A)
    (hL : ∀ w, Continuous fun z ↦ L (ρ z w)) {φ : finiteAdelicUnitaryGroup E ι → W}
    (hφ : IsLocallyConstant φ) : Continuous (adelicFunction ρ L φ) := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  -- near `g`, the finite component stays where `φ` takes the value `φ(g_f)`
  have hev : adelicFunction ρ L φ =ᶠ[𝓝 g] fun h ↦
      L (ρ (adelicUnitaryGroup.infinitePart E s h)⁻¹ (φ (adelicUnitaryGroup.finitePart E s g))) :=
    ((adelicUnitaryGroup.continuous_finitePart s).continuousAt.eventually
      (hφ.eventually_eq _)).mono fun h hh ↦ by simp [hh]
  refine ContinuousAt.congr ?_ hev.symm
  exact ((hL _).comp ((adelicUnitaryGroup.continuous_infinitePart s).inv)).continuousAt

/-- **The `φ_L` determine `φ`**: for a projective module `W` over a commutative semiring, two
functions `φ, ψ : G_f → W` are equal exactly when `φ_L = ψ_L` for every linear form `L`, as
`φ_L(1, g) = L(φ(g))` and linear forms separate points of a projective module. -/
theorem forall_adelicFunction_eq_iff [Module.Projective A W]
    {φ ψ : finiteAdelicUnitaryGroup E ι → W} :
    (∀ L : W →ₗ[A] A, adelicFunction ρ L φ = adelicFunction ρ L ψ) ↔ φ = ψ := by
  refine ⟨fun h ↦ funext fun g ↦ Module.eval_apply_injective A <| LinearMap.ext fun L ↦ ?_,
    fun h _ ↦ h ▸ rfl⟩
  simpa only [Module.Dual.eval_apply, adelicFunction_ofFinite] using
    congrFun (h L) (adelicUnitaryGroup.ofFinite E s g)

end Representation

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (infiniteAdelicUnitaryGroup E s) W}

/-- **The scalar functions of an algebraic modular form are automorphic.** If `φ` is an algebraic
modular form on `V` and the matrix coefficients `z ↦ L(ρ(z) w)` are continuous, then `φ_L` is
continuous and left invariant under the rational points. -/
theorem isAutomorphicFunction_adelicFunction [TopologicalSpace A] {L : W →ₗ[A] A}
    (hL : ∀ w, Continuous fun z ↦ L (ρ z w))
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularForms ρ) :
    V.IsAutomorphicFunction (adelicFunction ρ L φ.val) where
  continuous :=
    continuous_adelicFunction ρ L hL (V.isLocallyConstant_val_of_mem_algebraicModularForms ρ hφ)
  rationalPoint_mul _ hγ g := adelicFunction_rationalPoint_mul ρ L φ.property hγ g

end TauCeti.FramedHermitianSpace
