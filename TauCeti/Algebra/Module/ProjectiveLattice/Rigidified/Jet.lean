/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Determinant
public import TauCeti.Algebra.Module.ProjectiveLattice.Rigidified.GeneralLinearGroup
public import TauCeti.LinearAlgebra.Matrix.Determinant.Locus

/-!
# Finite jets of rigidified lattices

Let `B → K` be an injective map and `B → C` a map of commutative rings. A rigidified lattice whose
lattice `Λ` is contained in the standard lattice `B^ι` has a *jet*, the matrix over `C` of the
composite `C^ι ≃ C ⊗[B] Λ → C^ι` of its trivialization with the reduction of the inclusion. It is
the reduction of any matrix over `B` lifting the trivialization.

Let `π` lie in the Jacobson radical of `B` and become a unit in `K`, and let `B → C` be surjective
with kernel contained in `(π ^ h)`, such as `B → B ⧸ (π ^ h)`. The jet of a rigidified lattice of
determinant `π ^ N` lies in the determinant locus over `C`
(`TauCeti.RigidifiedLattice.jet_mem_detLocus`). For `N ≤ h` it determines the lattice
(`TauCeti.RigidifiedLattice.lattice_eq_of_jet_eq`), though not the trivialization. For `N < h`,
choosing a section of the entrywise reduction of matrices identifies the rigidified lattices of
determinant `π ^ N` with the pairs `(A, γ)` of a matrix `A` in the determinant locus over `C` and an
element `γ` of `GL ι C` with `A * γ = A` (`TauCeti.RigidifiedLattice.stabilizerEquiv`). The
inequality `N < h` is strict: modulo `π ^ N` the determinants `π ^ N` and `0` both vanish.

## Main definitions

* `TauCeti.RigidifiedLattice.jet`: the jet of a rigidified lattice contained in the standard
  lattice.
* `TauCeti.RigidifiedLattice.ofDetLocus`: the rigidified lattice of a matrix over `B` in the
  determinant locus.
* `TauCeti.RigidifiedLattice.stabilizerEquiv`: rigidified lattices of determinant `π ^ N` as pairs
  `(A, γ)` with `A * γ = A`.

## Main results

* `TauCeti.RigidifiedLattice.IsLift.jet_eq`: the jet is the reduction of any integral lift.
* `TauCeti.RigidifiedLattice.jet_mulVec`, `TauCeti.RigidifiedLattice.jet_mulVec_of_triv_eq`: the
  action of the jet on vectors.
* `TauCeti.RigidifiedLattice.jet_op_smul`: the jet of `op γ • x` is the jet of `x` times `γ`.
* `TauCeti.RigidifiedLattice.mem_integral_iff_mem_range_jet`: for `N ≤ h`, the lattice is the
  preimage of the column span of the jet.
* `TauCeti.RigidifiedLattice.integral_lattice_ofDetLocus`: the lattice of a matrix in the
  determinant locus is its column span.
* `TauCeti.RigidifiedLattice.jet_stabilizerEquiv`,
  `TauCeti.RigidifiedLattice.stabilizerEquiv_symm_fst`: the matrix component of the equivalence is
  the jet.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open Matrix MulOpposite
open scoped TensorProduct

namespace TauCeti.RigidifiedLattice

open ProjectiveLattice

variable {B K C ι : Type*} [CommRing B] [CommRing K] [CommRing C] [Algebra B K] [Algebra B C]
  [Fintype ι] [DecidableEq ι] [FaithfulSMul B K]

section Jet

/-- The *jet* of a rigidified lattice `x` whose lattice `Λ` is contained in the standard lattice
`B^ι`: the matrix over `C` of the composite of the trivialization of `x` with the reduction
`C ⊗[B] Λ → C^ι` of the inclusion `Λ → B^ι`. -/
noncomputable def jet (x : RigidifiedLattice B K C ι) (h : x.lattice ≤ standard B K ι) :
    Matrix ι ι C :=
  LinearMap.toMatrix' (((Algebra.linearMap B C).compLeft ι ∘ₗ x.lattice.toPi h).liftBaseChange C ∘ₗ
    x.triv.toLinearMap)

variable {x y : RigidifiedLattice B K C ι}

private theorem jet_congr (hxy : x = y) (h : x.lattice ≤ standard B K ι) :
    x.jet h = y.jet (hxy ▸ h) := by
  subst hxy
  rfl

/-- The jet acts on `C^ι` as the trivialization followed by the reduction `C ⊗[B] Λ → C^ι` of the
inclusion `Λ → B^ι`. -/
theorem jet_mulVec (h : x.lattice ≤ standard B K ι) (v : ι → C) :
    x.jet h *ᵥ v = ((Algebra.linearMap B C).compLeft ι ∘ₗ x.lattice.toPi h).liftBaseChange C
      (x.triv v) := by
  rw [jet, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-- If the trivialization of `x` sends `w` to the class of a vector `u` of the lattice, the jet of
`x` sends `w` to the reduction of `u`. -/
theorem jet_mulVec_of_triv_eq (h : x.lattice ≤ standard B K ι) {w : ι → C}
    {u : x.lattice.toSubmodule} (hw : x.triv w = 1 ⊗ₜ u) :
    x.jet h *ᵥ w = algebraMap B C ∘ x.lattice.toPi h u := by
  rw [jet_mulVec, hw]
  ext i
  simp

/-- The jet of `x` is the reduction of any matrix over `B` lifting the trivialization of `x`. -/
theorem IsLift.jet_eq {A : Matrix ι ι B} (hA : x.IsLift (A.map (algebraMap B K)))
    (h : x.lattice ≤ standard B K ι) : x.jet h = A.map (algebraMap B C) := by
  ext i j
  have hj := congrFun (jet_mulVec_of_triv_eq h (hA.triv_single j)) i
  have hpi : x.lattice.toPi h ⟨_, hA.col_mem j⟩ = A.col j :=
    toPi_eq h (funext fun i ↦ by simp)
  rw [hpi] at hj
  simpa using hj

omit [Fintype ι] in
/-- If `B → C` is surjective and the lattice of `x` is contained in the standard lattice, the
trivialization of `x` has a lift with entries in `B`. -/
theorem exists_isLift_map [Finite ι] (hC : Function.Surjective (algebraMap B C))
    (h : x.lattice ≤ standard B K ι) :
    ∃ A : Matrix ι ι B, x.IsLift (A.map (algebraMap B K)) := by
  obtain ⟨g, hg⟩ := x.exists_isLift hC
  choose A hA using fun i j ↦ mem_standard.mp (h (hg.col_mem j)) i
  obtain rfl : (of A).map (algebraMap B K) = g := ext hA
  exact ⟨of A, hg⟩

/-- Changing the trivialization by `γ` multiplies the jet by `γ` on the right. -/
@[simp]
theorem jet_op_smul (γ : GL ι C) (h : (op γ • x).lattice ≤ standard B K ι) :
    (op γ • x).jet h = x.jet (lattice_op_smul γ x ▸ h) * γ := by
  refine mulVec_injective (funext fun v ↦ ?_)
  obtain ⟨Λ, e⟩ := x
  rw [jet_congr (op_smul_mk γ Λ e) h, ← mulVec_mulVec, jet_mulVec, jet_mulVec,
    LinearEquiv.trans_apply]
  simp

/-- The jet of the rigidified lattice of an invertible matrix `g` with entries in `B` is the
reduction of `g`. -/
theorem jet_ofGL {g : GL ι K} {A : Matrix ι ι B} (hA : A.map (algebraMap B K) = g)
    (h : (ofGL B C g).lattice ≤ standard B K ι) :
    (ofGL B C g).jet h = A.map (algebraMap B C) :=
  IsLift.jet_eq (hA ▸ isLift_ofGL g) h

variable {π : B} {N h : ℕ}

/-- If `B → C` is surjective with kernel in the Jacobson radical of `B`, a rigidified lattice of
determinant `π ^ N` is the rigidified lattice of a matrix over `B` in the determinant locus. -/
theorem exists_ofGL_eq_of_hasDeterminant (hC : Function.Surjective (algebraMap B C))
    (hker : RingHom.ker (algebraMap B C) ≤ Ring.jacobson B)
    (hx : x.lattice.HasDeterminant (π ^ N)) :
    ∃ A ∈ detLocus ι π N, ∃ g : GL ι K, A.map (algebraMap B K) = g ∧ ofGL B C g = x := by
  obtain ⟨g, rfl⟩ := ofGL_surjective hC hker x
  rw [lattice_ofGL] at hx
  obtain ⟨A, hA, hdet⟩ := hasDeterminant_GL_smul_standard_iff.mp hx
  exact ⟨A, mem_detLocus_iff_associated.mpr hdet, g, hA, rfl⟩

/-- Let `B → C` be surjective with kernel in the Jacobson radical of `B`. If the lattice of `x` has
determinant `π ^ N`, the jet of `x` lies in the determinant locus of `C` for the image of `π`. -/
theorem jet_mem_detLocus (hC : Function.Surjective (algebraMap B C))
    (hker : RingHom.ker (algebraMap B C) ≤ Ring.jacobson B)
    (hx : x.lattice.HasDeterminant (π ^ N)) :
    x.jet hx.le_standard ∈ detLocus ι (algebraMap B C π) N := by
  obtain ⟨A, hAπ, g, hA, rfl⟩ := exists_ofGL_eq_of_hasDeterminant hC hker hx
  rw [jet_ofGL hA]
  exact map_mem_detLocus _ hAπ

/-- Let `B → C` be surjective with kernel contained in `(π ^ h)`, and let the lattice of `x` have
determinant `π ^ N` with `N ≤ h`. A vector `v` of `B^ι` lies in the lattice of `x` exactly when its
reduction lies in the column span of the jet of `x`. -/
theorem mem_integral_iff_mem_range_jet (hC : Function.Surjective (algebraMap B C))
    (hker : RingHom.ker (algebraMap B C) ≤ Ideal.span {π ^ h}) (hNh : N ≤ h)
    (hx : x.lattice.HasDeterminant (π ^ N)) {v : ι → B} :
    v ∈ x.lattice.integral ↔
      algebraMap B C ∘ v ∈ LinearMap.range (x.jet hx.le_standard).mulVecLin := by
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := x.triv.surjective (1 ⊗ₜ ⟨algebraMap B K ∘ v, mem_integral.mp hv⟩)
    exact ⟨w, by rw [mulVecLin_apply, jet_mulVec_of_triv_eq _ hw, toPi_eq hx.le_standard rfl]⟩
  · rintro ⟨w, hw⟩
    rw [mulVecLin_apply] at hw
    obtain ⟨u, hu⟩ := TensorProduct.mk_surjective B x.lattice.toSubmodule C hC (x.triv w)
    have huv : algebraMap B C ∘ x.lattice.toPi hx.le_standard u = algebraMap B C ∘ v :=
      (jet_mulVec_of_triv_eq _ hu.symm).symm.trans hw
    -- `v` differs from a vector of the lattice by a multiple of `π ^ N`.
    have hdvd (i : ι) : ∃ c, v i - x.lattice.toPi hx.le_standard u i = π ^ N * c :=
      (pow_dvd_pow π hNh).trans <| Ideal.mem_span_singleton.mp <| hker <|
        (RingHom.sub_mem_ker_iff _).mpr (congrFun huv i).symm
    choose z hz using hdvd
    obtain rfl : x.lattice.toPi hx.le_standard u + π ^ N • z = v := funext fun i ↦ by
      simp [← hz]
    exact add_mem (toPi_mem_integral _ u) (hx.smul_mem_integral z)

/-- **The lattice is determined by a finite jet.** Let `B → C` be surjective with kernel contained
in `(π ^ h)`, and `N ≤ h`. If the lattices of `x` and `y` have determinant `π ^ N` and `x` and `y`
have the same jet, their lattices are equal. -/
theorem lattice_eq_of_jet_eq (hC : Function.Surjective (algebraMap B C))
    (hker : RingHom.ker (algebraMap B C) ≤ Ideal.span {π ^ h}) (hNh : N ≤ h)
    (hx : x.lattice.HasDeterminant (π ^ N)) (hy : y.lattice.HasDeterminant (π ^ N))
    (hxy : x.jet hx.le_standard = y.jet hy.le_standard) : x.lattice = y.lattice := by
  rw [← toSubmodule_inj, ← map_integral hx.le_standard, ← map_integral hy.le_standard]
  refine congrArg _ (Submodule.ext fun v ↦ ?_)
  rw [mem_integral_iff_mem_range_jet hC hker hNh hx,
    mem_integral_iff_mem_range_jet hC hker hNh hy, hxy]

end Jet

section Stabilizer

variable {π : B} {N h : ℕ}

variable (C) in
/-- The rigidified lattice of a matrix `A` over `B` in the determinant locus of `π ^ N`, where `π`
becomes a unit in `K`: its lattice is the column span of `A`, and its trivialization sends the
standard basis vectors to the classes of the columns of `A`. -/
noncomputable def ofDetLocus (hπK : IsUnit (algebraMap B K π)) (A : detLocus ι π N) :
    RigidifiedLattice B K C ι :=
  ofGL B C (isUnit_map_of_mem_detLocus hπK A.property).unit

variable {hπK : IsUnit (algebraMap B K π)}

/-- If `g : GL ι K` is the image of `A`, the rigidified lattice of `A` is that of `g`. -/
theorem ofDetLocus_eq_ofGL {A : detLocus ι π N} {g : GL ι K}
    (hg : (A : Matrix ι ι B).map (algebraMap B K) = g) : ofDetLocus C hπK A = ofGL B C g :=
  congrArg (ofGL B C) (Units.ext hg)

/-- The image of `A` over `K` lifts the trivialization of the rigidified lattice of `A`. -/
theorem isLift_ofDetLocus (A : detLocus ι π N) :
    (ofDetLocus C hπK A).IsLift ((A : Matrix ι ι B).map (algebraMap B K)) := by
  obtain ⟨g, hg⟩ := isUnit_map_of_mem_detLocus hπK A.property
  rw [ofDetLocus_eq_ofGL hg.symm, ← hg]
  exact isLift_ofGL g

/-- The lattice of `A` in the determinant locus of `π ^ N` has determinant `π ^ N`. -/
theorem hasDeterminant_lattice_ofDetLocus (A : detLocus ι π N) :
    (ofDetLocus C hπK A).lattice.HasDeterminant (π ^ N) := by
  rw [ofDetLocus, lattice_ofGL, hasDeterminant_GL_smul_standard_iff]
  exact ⟨A, (IsUnit.unit_spec _).symm, mem_detLocus_iff_associated.mp A.property⟩

/-- The integral vectors of the lattice of a matrix `A` in the determinant locus are the column span
of `A`. -/
@[simp]
theorem integral_lattice_ofDetLocus (A : detLocus ι π N) :
    (ofDetLocus C hπK A).lattice.integral = LinearMap.range (A : Matrix ι ι B).mulVecLin := by
  obtain ⟨g, hg⟩ := isUnit_map_of_mem_detLocus hπK A.property
  rw [ofDetLocus_eq_ofGL hg.symm, lattice_ofGL, integral_GL_smul_standard hg.symm]

/-- The jet of the rigidified lattice of `A` is the reduction of `A`. -/
@[simp]
theorem jet_ofDetLocus (A : detLocus ι π N) (h : (ofDetLocus C hπK A).lattice ≤ standard B K ι) :
    (ofDetLocus C hπK A).jet h = (A : Matrix ι ι B).map (algebraMap B C) :=
  (isLift_ofDetLocus A).jet_eq h

section Equiv

variable {ϖ : C} (hC : Function.Surjective (algebraMap B C))
  (hker : RingHom.ker (algebraMap B C) ≤ Ideal.span {π ^ h}) (hπ : π ∈ Ring.jacobson B)
  (hNh : N < h) (hπK : IsUnit (algebraMap B K π)) (hϖ : algebraMap B C π = ϖ)
  (s : Matrix ι ι C → Matrix ι ι B) (hs : ∀ A, (s A).map (algebraMap B C) = A)

include hC hker hπ hNh hϖ hs in
omit [FaithfulSMul B K] in
private theorem section_mem_detLocus {A : Matrix ι ι C} (hA : A ∈ detLocus ι ϖ N) :
    s A ∈ detLocus ι π N :=
  (map_mem_detLocus_iff hC hker hπ hNh).mp (by rwa [hs, hϖ])

/-- The rigidified lattice of determinant `π ^ N` attached to a pair `(A, γ)` with `A` in the
determinant locus over `C` and `A * γ = A`: the lattice spanned by the columns of the lift `s A`,
with the trivialization given by these columns changed by `γ`. -/
private noncomputable def ofStabilizer (q : detLocusStabilizer ι ϖ N) :
    {x : RigidifiedLattice B K C ι // x.lattice.HasDeterminant (π ^ N)} :=
  ⟨op q.val.2 • ofDetLocus C hπK ⟨s q.val.1, section_mem_detLocus hC hker hπ hNh hϖ s hs
    (mem_detLocusStabilizer_iff.mp q.property).1⟩, by
    rw [lattice_op_smul]
    exact hasDeterminant_lattice_ofDetLocus _⟩

private theorem coe_ofStabilizer (q : detLocusStabilizer ι ϖ N) :
    (ofStabilizer hC hker hπ hNh hπK hϖ s hs q).val =
      op q.val.2 • ofDetLocus C hπK ⟨s q.val.1, section_mem_detLocus hC hker hπ hNh hϖ s hs
        (mem_detLocusStabilizer_iff.mp q.property).1⟩ :=
  rfl

private theorem jet_ofStabilizer (q : detLocusStabilizer ι ϖ N) :
    (ofStabilizer hC hker hπ hNh hπK hϖ s hs q).val.jet
      (ofStabilizer hC hker hπ hNh hπK hϖ s hs q).property.le_standard = q.val.1 := by
  rw [ofStabilizer, jet_op_smul, jet_ofDetLocus, hs, (mem_detLocusStabilizer_iff.mp q.property).2]

private theorem ofStabilizer_bijective :
    Function.Bijective (ofStabilizer (N := N) hC hker hπ hNh hπK hϖ s hs) := by
  refine ⟨fun q q' hq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hA : q.val.1 = q'.val.1 := by
      rw [← jet_ofStabilizer hC hker hπ hNh hπK hϖ s hs q,
        ← jet_ofStabilizer hC hker hπ hNh hπK hϖ s hs q']
      exact jet_congr congr($(hq).val) _
    obtain ⟨⟨A, γ⟩, hγ⟩ := q
    obtain ⟨⟨A', γ'⟩, hγ'⟩ := q'
    obtain rfl : A = A' := hA
    have h := congrArg Subtype.val hq
    rw [coe_ofStabilizer, coe_ofStabilizer] at h
    obtain rfl : γ = γ' :=
      (existsUnique_op_smul_eq_iff.mpr (lattice_op_smul γ' _).symm).unique h rfl
    rfl
  · have hker' : RingHom.ker (algebraMap B C) ≤ Ring.jacobson B := hker.trans <|
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_of_mem _ hπ _ (by omega))
    have hA := hϖ ▸ jet_mem_detLocus hC hker' hx
    have hsA := section_mem_detLocus hC hker hπ hNh hϖ s hs hA
    -- The lattice spanned by the columns of the lift of the jet of `x` is the lattice of `x`.
    have hlattice : (ofDetLocus C hπK ⟨_, hsA⟩).lattice = x.lattice :=
      lattice_eq_of_jet_eq hC hker hNh.le (hasDeterminant_lattice_ofDetLocus _) hx
        (by rw [jet_ofDetLocus, hs])
    obtain ⟨γ, hγ, -⟩ := existsUnique_op_smul_eq_iff.mpr hlattice
    refine ⟨⟨(x.jet hx.le_standard, γ), mem_detLocusStabilizer_iff.mpr ⟨hA, ?_⟩⟩,
      Subtype.ext ((coe_ofStabilizer ..).trans hγ)⟩
    have h := jet_op_smul (x := ofDetLocus C hπK ⟨_, hsA⟩) γ (hγ.symm ▸ hx.le_standard)
    rw [jet_ofDetLocus, hs] at h
    exact h.symm.trans (jet_congr hγ _)

/-- **Finite jets of rigidified lattices.** Let `π` lie in the Jacobson radical of `B` and become a
unit in `K`, let `N < h`, and let `B → C` be surjective with kernel contained in `(π ^ h)`, such as
the reduction modulo `π ^ h`. Let `ϖ` be the image of `π` in `C`, and `s` a section of the entrywise
reduction of matrices.

Then the rigidified lattices of determinant `π ^ N` correspond to the pairs `(A, γ)` of a matrix `A`
over `C` in the determinant locus and an element `γ : GL ι C` with `A * γ = A`. The pair `(A, γ)`
corresponds to the lattice spanned by the columns of the lift `s A`, with the trivialization given
by these columns changed by `γ`; the matrix `A` is the jet of the rigidified lattice, and only the
component `γ` depends on `s`. -/
noncomputable def stabilizerEquiv : detLocusStabilizer ι ϖ N ≃
    {x : RigidifiedLattice B K C ι // x.lattice.HasDeterminant (π ^ N)} :=
  .ofBijective _ (ofStabilizer_bijective hC hker hπ hNh hπK hϖ s hs)

private theorem stabilizerEquiv_apply (q : detLocusStabilizer ι ϖ N) :
    stabilizerEquiv hC hker hπ hNh hπK hϖ s hs q = ofStabilizer hC hker hπ hNh hπK hϖ s hs q :=
  rfl

/-- If `g : GL ι K` is the image of the lift `s A`, then `stabilizerEquiv` sends `(A, γ)` to the
rigidified lattice of `g` with its trivialization changed by `γ`. -/
theorem coe_stabilizerEquiv (q : detLocusStabilizer ι ϖ N) {g : GL ι K}
    (hg : (s q.val.1).map (algebraMap B K) = g) :
    (stabilizerEquiv hC hker hπ hNh hπK hϖ s hs q).val = op q.val.2 • ofGL B C g := by
  rw [stabilizerEquiv_apply, coe_ofStabilizer, ofDetLocus_eq_ofGL hg]

/-- The jet of the rigidified lattice corresponding to `(A, γ)` is `A`. -/
@[simp]
theorem jet_stabilizerEquiv (q : detLocusStabilizer ι ϖ N)
    (h' : (stabilizerEquiv hC hker hπ hNh hπK hϖ s hs q).val.lattice ≤ standard B K ι) :
    (stabilizerEquiv hC hker hπ hNh hπK hϖ s hs q).val.jet h' = q.val.1 :=
  (jet_congr congr($(stabilizerEquiv_apply hC hker hπ hNh hπK hϖ s hs q).val) h').trans
    (jet_ofStabilizer hC hker hπ hNh hπK hϖ s hs q)

/-- The matrix component of `stabilizerEquiv` is the jet. -/
@[simp]
theorem stabilizerEquiv_symm_fst
    (x : {x : RigidifiedLattice B K C ι // x.lattice.HasDeterminant (π ^ N)}) :
    ((stabilizerEquiv hC hker hπ hNh hπK hϖ s hs).symm x).val.1 =
      x.val.jet x.property.le_standard := by
  obtain ⟨q, rfl⟩ := (stabilizerEquiv hC hker hπ hNh hπK hϖ s hs).surjective x
  rw [Equiv.symm_apply_apply, jet_stabilizerEquiv]

end Equiv

end Stabilizer

end TauCeti.RigidifiedLattice
