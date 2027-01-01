/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import Mathlib.RingTheory.QuotSMulTop
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

/-!
# Quotients by global functions

For a sheaf of modules `M` and a global function `f`, `scalarQuotient` is the cokernel `M/fM`.
Divisibility `f ∣ g` gives reduction maps `M/gM → M/fM`, which commute with the quotient
projections and satisfy the identity and composition laws. A factorization `g = f * c`
gives a morphism of cokernel sequences multiplying the left coefficient by `c`.
A morphism of sheaves of modules induces maps of quotients by the same function, functorially
and compatibly with reduction, and multiplication by `f` is zero on `M/fM`.
The power quotients `M/fⁿM` and their reductions are specializations of these constructions.
These constructions do not require regularity of the functions or sheaf cohomology.

For quasi-coherent `M`, sections over an affine open `U` commute with these quotients: reduction
identifies `Γ(U, M/fM)` with `Γ(U, M)/fΓ(U, M)` (`sectionsScalarQuotientEquiv`).

For a nilpotent `f`, Nakayama's lemma holds in the form that a morphism `N ⟶ M` which is an
epimorphism modulo `f` is an epimorphism (`epi_of_isNilpotent_of_epi_comp_cokernel_π`). Pullback
along a morphism `g` of schemes commutes with these quotients, `g^*(M/fM) ≅ g^*M/(g^♯ f)`
(`pullbackScalarQuotientIso`), which gives a morphism from the pullback of the kernel sequence
of `M ⟶ M/fM` to that of `g^*M ⟶ g^*M/(g^♯ f)` (`pullbackScalarQuotientKernelSequenceHom`).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Pointwise

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

/-- The sheaf quotient `M/fM`, computed as the cokernel of multiplication by `f`. -/
abbrev scalarQuotient (f : Γ(X, ⊤)) : X.Modules :=
  cokernel (M.globalSectionsSmul f)

/-- The canonical reduction `M/gM → M/fM` when `f ∣ g`. -/
def scalarQuotientTransition {f g : Γ(X, ⊤)} (h : f ∣ g) :
    M.scalarQuotient g ⟶ M.scalarQuotient f :=
  cokernel.desc _ (cokernel.π (M.globalSectionsSmul f)) (by
    obtain ⟨c, rfl⟩ := h
    rw [globalSectionsSmul_mul, Category.assoc, cokernel.condition, comp_zero])

/-- Reduction commutes with the quotient projections. -/
@[reassoc (attr := simp)]
lemma π_comp_scalarQuotientTransition {f g : Γ(X, ⊤)} (h : f ∣ g) :
    cokernel.π (M.globalSectionsSmul g) ≫ M.scalarQuotientTransition h =
      cokernel.π (M.globalSectionsSmul f) :=
  cokernel.π_desc _ _ _

/-- Reduction of quotient sheaves is an epimorphism. -/
instance epi_scalarQuotientTransition {f g : Γ(X, ⊤)} (h : f ∣ g) :
    Epi (M.scalarQuotientTransition h) :=
  epi_of_epi_fac (M.π_comp_scalarQuotientTransition h)

/-- Reduction without changing the scalar is the identity. -/
@[simp]
lemma scalarQuotientTransition_id (f : Γ(X, ⊤)) :
    M.scalarQuotientTransition (dvd_refl f) = 𝟙 (M.scalarQuotient f) := by
  apply (cancel_epi (cokernel.π (M.globalSectionsSmul f))).mp
  simp

/-- Reducing scalar quotients in two steps agrees with direct reduction. -/
@[reassoc (attr := simp)]
lemma scalarQuotientTransition_comp {f g k : Γ(X, ⊤)} (hgk : g ∣ k) (hfg : f ∣ g) :
    M.scalarQuotientTransition hgk ≫ M.scalarQuotientTransition hfg =
      M.scalarQuotientTransition (hfg.trans hgk) := by
  apply (cancel_epi (cokernel.π (M.globalSectionsSmul k))).mp
  simp

/-- A scalar factorization induces a map of cokernel sequences, with multiplication by `c`
on the left coefficient and the identity on the middle coefficient. -/
def scalarQuotientSequenceMap {f g c : Γ(X, ⊤)} (h : g = f * c) :
    ShortComplex.cokernelSequence (M.globalSectionsSmul g) ⟶
      ShortComplex.cokernelSequence (M.globalSectionsSmul f) where
  τ₁ := M.globalSectionsSmul c
  τ₂ := 𝟙 M
  τ₃ := M.scalarQuotientTransition ⟨c, h⟩
  comm₁₂ := by
    dsimp only [ShortComplex.cokernelSequence]
    rw [Category.comp_id, ← globalSectionsSmul_mul, h]
  comm₂₃ := by
    dsimp only [ShortComplex.cokernelSequence]
    rw [Category.id_comp, π_comp_scalarQuotientTransition]

/-- The left component of the coefficient-sequence map is scalar multiplication. -/
@[simp]
lemma scalarQuotientSequenceMap_τ₁ {f g c : Γ(X, ⊤)} (h : g = f * c) :
    (M.scalarQuotientSequenceMap h).τ₁ = M.globalSectionsSmul c := by
  rfl

/-- The middle component of the coefficient-sequence map is the identity. -/
@[simp]
lemma scalarQuotientSequenceMap_τ₂ {f g c : Γ(X, ⊤)} (h : g = f * c) :
    (M.scalarQuotientSequenceMap h).τ₂ = 𝟙 M := by
  rfl

/-- The right component of the coefficient-sequence map is reduction of quotients. -/
@[simp]
lemma scalarQuotientSequenceMap_τ₃ {f g c : Γ(X, ⊤)} (h : g = f * c) :
    (M.scalarQuotientSequenceMap h).τ₃ = M.scalarQuotientTransition ⟨c, h⟩ := by
  rfl

/-- Multiplication by `f` is zero on the quotient `M/fM`. -/
@[simp]
lemma globalSectionsSmul_scalarQuotient_self (f : Γ(X, ⊤)) :
    (M.scalarQuotient f).globalSectionsSmul f = 0 := by
  rw [← cancel_epi (cokernel.π (M.globalSectionsSmul f)), comp_zero,
    ← globalSectionsSmul_naturality, cokernel.condition]

variable {M} {N P : X.Modules}

/-- A morphism `M ⟶ N` induces the morphism `M/fM → N/fN` of quotients. -/
def scalarQuotientMap (φ : M ⟶ N) (f : Γ(X, ⊤)) :
    M.scalarQuotient f ⟶ N.scalarQuotient f :=
  cokernel.desc _ (φ ≫ cokernel.π (N.globalSectionsSmul f)) (by
    rw [globalSectionsSmul_naturality_assoc, cokernel.condition, comp_zero])

/-- The induced map of quotients commutes with the quotient projections. -/
@[reassoc (attr := simp)]
lemma π_comp_scalarQuotientMap (φ : M ⟶ N) (f : Γ(X, ⊤)) :
    cokernel.π (M.globalSectionsSmul f) ≫ scalarQuotientMap φ f =
      φ ≫ cokernel.π (N.globalSectionsSmul f) :=
  cokernel.π_desc _ _ _

/-- The identity induces the identity of quotients. -/
@[simp]
lemma scalarQuotientMap_id (f : Γ(X, ⊤)) :
    scalarQuotientMap (𝟙 M) f = 𝟙 (M.scalarQuotient f) := by
  apply (cancel_epi (cokernel.π (M.globalSectionsSmul f))).mp
  simp

/-- Inducing maps of quotients is compatible with composition. -/
@[simp, reassoc]
lemma scalarQuotientMap_comp (φ : M ⟶ N) (ψ : N ⟶ P) (f : Γ(X, ⊤)) :
    scalarQuotientMap (φ ≫ ψ) f = scalarQuotientMap φ f ≫ scalarQuotientMap ψ f := by
  apply (cancel_epi (cokernel.π (M.globalSectionsSmul f))).mp
  simp

/-- Induced maps of quotients commute with reduction `M/gM → M/fM`. -/
@[reassoc (attr := simp)]
lemma scalarQuotientMap_comp_scalarQuotientTransition (φ : M ⟶ N) {f g : Γ(X, ⊤)} (h : f ∣ g) :
    scalarQuotientMap φ g ≫ N.scalarQuotientTransition h =
      M.scalarQuotientTransition h ≫ scalarQuotientMap φ f := by
  apply (cancel_epi (cokernel.π (M.globalSectionsSmul g))).mp
  simp

variable (M)

/-- The sheaf quotient `M/fⁿM`. -/
abbrev scalarPowerQuotient (f : Γ(X, ⊤)) (n : ℕ) : X.Modules :=
  M.scalarQuotient (f ^ n)

/-- The canonical reduction `M/fⁿM → M/fᵐM` for `m ≤ n`. -/
abbrev scalarPowerQuotientTransition (f : Γ(X, ⊤)) {m n : ℕ} (h : m ≤ n) :
    M.scalarPowerQuotient f n ⟶ M.scalarPowerQuotient f m :=
  M.scalarQuotientTransition (pow_dvd_pow f h)

variable {M} in
/-- **Nakayama's lemma** for a nilpotent global function `f`: a morphism `φ : N ⟶ M` whose
composite with the quotient map `M ⟶ M/fM` is an epimorphism is itself an epimorphism. -/
theorem epi_of_isNilpotent_of_epi_comp_cokernel_π {N : X.Modules} (φ : N ⟶ M) {f : Γ(X, ⊤)}
    (hf : IsNilpotent f) (hφ : Epi (φ ≫ cokernel.π (M.globalSectionsSmul f))) : Epi φ := by
  -- Multiplication by `f` on the cokernel `C` of `φ` is an epimorphism: the quotient
  -- `C ⟶ C/fC` vanishes, because its composite with `M ⟶ C` factors through `M/fM` by a map
  -- killed by the epimorphism `N ⟶ M/fM`.
  have hC : Epi ((cokernel φ).globalSectionsSmul f) := by
    refine Abelian.epi_of_cokernel_π_eq_zero _ ?_
    have h₁ : M.globalSectionsSmul f ≫ cokernel.π φ ≫
        cokernel.π ((cokernel φ).globalSectionsSmul f) = 0 := by
      rw [← Category.assoc, globalSectionsSmul_naturality, Category.assoc, cokernel.condition,
        comp_zero]
    have hr : cokernel.desc _ _ h₁ = 0 :=
      (cancel_epi (φ ≫ cokernel.π (M.globalSectionsSmul f))).1 (by
        rw [comp_zero, Category.assoc, cokernel.π_desc, ← Category.assoc, cokernel.condition,
          zero_comp])
    refine (cancel_epi (cokernel.π φ)).1 ?_
    rw [comp_zero, ← cokernel.π_desc (M.globalSectionsSmul f) _ h₁, hr, comp_zero]
  -- Then multiplication by `fⁿ = 0` is an epimorphism, so the cokernel of `φ` is zero.
  have hpow (k : ℕ) : Epi ((cokernel φ).globalSectionsSmul (f ^ k)) := by
    induction k with
    | zero => simpa using (inferInstance : Epi (𝟙 (cokernel φ)))
    | succ k ih =>
      rw [pow_succ, globalSectionsSmul_mul]
      infer_instance
  obtain ⟨n, hn⟩ := hf
  have hzero := hpow n
  rw [hn, globalSectionsSmul_zero] at hzero
  exact Abelian.epi_of_cokernel_π_eq_zero _
    ((@IsZero.of_epi_zero _ _ _ (cokernel φ) (cokernel φ) hzero).eq_of_tgt _ _)

section Sections

/-- On sections over an open `U`, the range of multiplication by a global function `r` is
`rΓ(U, M)`. -/
theorem range_sectionsFunctor_map_globalSectionsSmul (r : Γ(X, ⊤)) (U : X.Opens) :
    LinearMap.range ((sectionsFunctor U).map (M.globalSectionsSmul r)).hom =
      X.presheaf.map U.leTop.op r • (⊤ : Submodule Γ(X, U) Γ(M, U)) := by
  refine Submodule.ext fun (s : Γ(M, U)) ↦ ?_
  -- The left side is a submodule of `(sectionsFunctor U).obj M`, so state membership in the right
  -- side with its module `Γ(M, U)` fixed.
  have h : s ∈ X.presheaf.map U.leTop.op r • (⊤ : Submodule Γ(X, U) Γ(M, U)) ↔
      ∃ t ∈ (⊤ : Submodule _ _), X.presheaf.map U.leTop.op r • t = s :=
    Submodule.mem_smul_pointwise_iff_exists _ _ _
  refine LinearMap.mem_range.trans (Iff.trans (exists_congr fun (t : Γ(M, U)) ↦ ?_) h.symm)
  rw [sectionsFunctor_map_hom_apply, globalSectionsSmul_app_apply]
  exact (and_iff_right Submodule.mem_top).symm

variable {U : X.Opens} [M.IsQuasicoherent]

/-- For a quasi-coherent sheaf `M`, a global function `r` and an affine open `U`, reduction
identifies the sections of `M/rM` over `U` with `Γ(U, M)/rΓ(U, M)`, linearly over the functions
on `U`. -/
def sectionsScalarQuotientEquiv (r : Γ(X, ⊤)) (hU : IsAffineOpen U) :
    Γ(M.scalarQuotient r, U) ≃ₗ[Γ(X, U)] QuotSMulTop (X.presheaf.map U.leTop.op r) Γ(M, U) :=
  sectionsCokernelEquiv (M.globalSectionsSmul r) hU ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (M.range_sectionsFunctor_map_globalSectionsSmul r U)

/-- Under `sectionsScalarQuotientEquiv`, the reduction of a section of `M` is its residue
class. -/
@[simp]
theorem sectionsScalarQuotientEquiv_π_app (r : Γ(X, ⊤)) (hU : IsAffineOpen U) (s : Γ(M, U)) :
    M.sectionsScalarQuotientEquiv r hU ((cokernel.π (M.globalSectionsSmul r)).app U s) =
      Submodule.Quotient.mk s :=
  -- `sectionsCokernelEquiv` types sections as `(sectionsFunctor U).obj M` rather than `Γ(M, U)`,
  -- so we compose the two named lemmas instead of rewriting.
  (congrArg (Submodule.quotEquivOfEq _ _ (M.range_sectionsFunctor_map_globalSectionsSmul r U))
    (sectionsCokernelEquiv_π_app (M.globalSectionsSmul r) hU s)).trans
    (Submodule.quotEquivOfEq_mk _ _ _ _)

/-- Under the inverse of `sectionsScalarQuotientEquiv`, the residue class of a section of `M` is
its reduction. -/
@[simp]
theorem sectionsScalarQuotientEquiv_symm_mk (r : Γ(X, ⊤)) (hU : IsAffineOpen U) (s : Γ(M, U)) :
    (M.sectionsScalarQuotientEquiv r hU).symm (Submodule.Quotient.mk s) =
      (cokernel.π (M.globalSectionsSmul r)).app U s := by
  rw [LinearEquiv.symm_apply_eq, sectionsScalarQuotientEquiv_π_app]

end Sections

section Pullback

variable {Y : Scheme.{u}} (g : Y ⟶ X) (f : Γ(X, ⊤))

/-- Pullback along `g` commutes with quotients by a global function:
`g^*(M/fM) ≅ g^*M / (g^♯ f) g^*M`. -/
def pullbackScalarQuotientIso :
    (pullback g).obj (M.scalarQuotient f) ≅ ((pullback g).obj M).scalarQuotient (g.appTop f) :=
  PreservesCokernel.iso (pullback g) (M.globalSectionsSmul f) ≪≫
    cokernelIsoOfEq (pullback_map_globalSectionsSmul g M f)

/-- The comparison `g^*(M/fM) ≅ g^*M / (g^♯ f) g^*M` is compatible with the quotient maps. -/
@[reassoc (attr := simp)]
lemma pullback_map_π_comp_pullbackScalarQuotientIso_hom :
    (pullback g).map (cokernel.π (M.globalSectionsSmul f)) ≫
        (M.pullbackScalarQuotientIso g f).hom =
      cokernel.π (((pullback g).obj M).globalSectionsSmul (g.appTop f)) := by
  simp [pullbackScalarQuotientIso]

/-- The pullback of the kernel of `M ⟶ M/fM` is killed by `g^*M ⟶ g^*M / (g^♯ f) g^*M`. -/
private lemma pullback_map_kernel_ι_comp_cokernel_π :
    (pullback g).map (kernel.ι (cokernel.π (M.globalSectionsSmul f))) ≫
      cokernel.π (((pullback g).obj M).globalSectionsSmul (g.appTop f)) = 0 := by
  rw [← M.pullback_map_π_comp_pullbackScalarQuotientIso_hom g f, ← Category.assoc,
    ← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]

/-- The morphism from the pullback along `g` of the kernel sequence of `M ⟶ M/fM` to the kernel
sequence of `g^*M ⟶ g^*M / (g^♯ f) g^*M`. It is the identity on `g^*M` and the comparison
`pullbackScalarQuotientIso` on the quotients. -/
def pullbackScalarQuotientKernelSequenceHom :
    (ShortComplex.kernelSequence (cokernel.π (M.globalSectionsSmul f))).map (pullback g) ⟶
      ShortComplex.kernelSequence
        (cokernel.π (((pullback g).obj M).globalSectionsSmul (g.appTop f))) where
  τ₁ := kernel.lift _ _ (M.pullback_map_kernel_ι_comp_cokernel_π g f)
  τ₂ := 𝟙 _
  τ₃ := (M.pullbackScalarQuotientIso g f).hom
  comm₁₂ := (kernel.lift_ι _ _ _).trans (Category.comp_id _).symm
  comm₂₃ :=
    (Category.id_comp _).trans (M.pullback_map_π_comp_pullbackScalarQuotientIso_hom g f).symm

/-- On kernels, the morphism of kernel sequences is the pullback of the inclusion. -/
@[simp, reassoc]
lemma pullbackScalarQuotientKernelSequenceHom_τ₁_ι :
    (M.pullbackScalarQuotientKernelSequenceHom g f).τ₁ ≫ kernel.ι _ =
      (pullback g).map (kernel.ι (cokernel.π (M.globalSectionsSmul f))) :=
  kernel.lift_ι _ _ (M.pullback_map_kernel_ι_comp_cokernel_π g f)

/-- The middle component of the morphism of kernel sequences is the identity. -/
@[simp]
lemma pullbackScalarQuotientKernelSequenceHom_τ₂ :
    (M.pullbackScalarQuotientKernelSequenceHom g f).τ₂ = 𝟙 _ := by
  rfl

/-- The right component of the morphism of kernel sequences is the comparison of quotients. -/
@[simp]
lemma pullbackScalarQuotientKernelSequenceHom_τ₃ :
    (M.pullbackScalarQuotientKernelSequenceHom g f).τ₃ = (M.pullbackScalarQuotientIso g f).hom := by
  rfl

end Pullback

end AlgebraicGeometry.Scheme.Modules
