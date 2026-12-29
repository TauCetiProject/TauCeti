/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import TauCeti.AlgebraicTopology.DoldKan.ModuleCat

/-!
# Normalized chains of a simplicial module as a quotient

Let `G` be a simplicial module over a ring `R`. Its **degenerate chains** of degree `n` are the sum
of the images of the degeneracies `sᵢ : Gₙ₋₁ → Gₙ`. They are the image of Mathlib's idempotent
`AlgebraicTopology.DoldKan.QInfty`, equivalently the kernel of the complementary idempotent
`AlgebraicTopology.DoldKan.PInfty`, so they form a subcomplex of the alternating face map complex
`K[G]`. The quotient is the **normalized chain complex** of `G`, and the quotient map is a homotopy
equivalence: `PInfty` descends to the quotient, the descended map is a section of the quotient map,
and Mathlib's homotopy from `PInfty` to the identity gives the other composite.

Mathlib's `AlgebraicTopology.normalizedMooreComplex` is the other model of the normalized chains,
the subcomplex of `K[G]` on which all but one of the faces vanish. The quotient is the model that is
computed by generators and relations.

## Main definitions

* `CategoryTheory.SimplicialObject.degenerateChains`: the submodule of degenerate `n`-chains.
* `CategoryTheory.SimplicialObject.normalizedQuotientComplex`: the quotient of `K[G]` by the
  degenerate chains.
* `CategoryTheory.SimplicialObject.normalizedQuotientComplexπ`: the quotient map.
* `CategoryTheory.SimplicialObject.normalizedQuotientComplexDesc`: a chain map out of `K[G]` that
  vanishes on the degenerate chains, descended to the normalized complex.
* `CategoryTheory.SimplicialObject.homotopyEquivNormalizedQuotientComplex`: the homotopy
  equivalence whose underlying map is the quotient map.
* `CategoryTheory.SimplicialObject.normalizedQuotientComplexMap`: functoriality in `G`.

## Main results

* `CategoryTheory.SimplicialObject.range_QInfty_f`,
  `CategoryTheory.SimplicialObject.mem_degenerateChains_iff`: the degenerate chains are the image of
  `QInfty` and the kernel of `PInfty`.
* `CategoryTheory.SimplicialObject.isIso_normalizedQuotientComplexπ_f_iff`,
  `CategoryTheory.SimplicialObject.isZero_normalizedQuotientComplex_X_iff`: in degree `n`, the
  quotient map is an isomorphism when no nonzero chain is degenerate, and the normalized complex
  vanishes when every chain is.
* `CategoryTheory.SimplicialObject.quasiIso_normalizedQuotientComplexπ`: the quotient map is a
  quasi-isomorphism.
* `CategoryTheory.SimplicialObject.exists_d_eq_of_mem_degenerateChains`: a degenerate chain which
  is a cycle is a boundary.
* `CategoryTheory.SimplicialObject.normalizedQuotientComplexπ_naturality`,
  `CategoryTheory.SimplicialObject.normalizedQuotientComplexSection_naturality`: the
  quotient map and its homotopy inverse are natural in `G`.
-/

public noncomputable section

universe u

open CategoryTheory Simplicial AlgebraicTopology AlgebraicTopology.DoldKan DoldKan

namespace CategoryTheory.SimplicialObject

variable {R : Type*} [Ring R] (G : SimplicialObject (ModuleCat.{u} R))

/-! ### Degenerate chains -/

/-- The **degenerate** `n`-chains of a simplicial module: the sum of the images of the degeneracies
into degree `n`. There are none in degree zero. -/
def degenerateChains : (n : ℕ) → Submodule R (G _⦋n⦌)
  | 0 => ⊥
  | n + 1 => ⨆ i : Fin (n + 1), LinearMap.range (G.σ i).hom

/-- There are no nonzero degenerate chains of degree zero. -/
@[simp]
theorem degenerateChains_zero : G.degenerateChains 0 = ⊥ :=
  (rfl)

/-- In positive degree the degenerate chains are the sum of the images of the degeneracies. -/
theorem degenerateChains_succ (n : ℕ) :
    G.degenerateChains (n + 1) = ⨆ i : Fin (n + 1), LinearMap.range (G.σ i).hom :=
  (rfl)

/-- The values of a degeneracy are degenerate. -/
theorem σ_mem_degenerateChains {n : ℕ} (i : Fin (n + 1)) (x : G _⦋n⦌) :
    G.σ i x ∈ G.degenerateChains (n + 1) :=
  Submodule.mem_iSup_of_mem i ⟨x, rfl⟩

/-- If the module of simplices in the preceding degree vanishes, there are no nonzero degenerate
chains. -/
theorem degenerateChains_eq_bot_of_isZero {n : ℕ} (h : ∀ m, m + 1 = n → Limits.IsZero (G _⦋m⦌)) :
    G.degenerateChains n = ⊥ := by
  cases n with
  | zero => exact G.degenerateChains_zero
  | succ m =>
    rw [degenerateChains_succ, iSup_eq_bot]
    exact fun i ↦ by rw [(h m rfl).eq_of_src (G.σ i) 0, ModuleCat.hom_zero, LinearMap.range_zero]

/-- A linear map vanishes on the degenerate chains exactly when it vanishes on degeneracies, in the
sense of Mathlib's Dold–Kan correspondence. -/
theorem degenerateChains_le_ker_iff {n : ℕ} {T : ModuleCat.{u} R} (f : G _⦋n⦌ ⟶ T) :
    G.degenerateChains n ≤ LinearMap.ker f.hom ↔ DegeneraciesVanish f := by
  cases n with
  | zero => exact iff_of_true bot_le ((degeneraciesVanish_zero_iff_true f).2 trivial)
  | succ n =>
    rw [degenerateChains_succ, iSup_le_iff, degeneraciesVanish_succ_iff]
    refine forall_congr' fun i ↦ LinearMap.range_le_ker_iff.trans ⟨fun h ↦ ModuleCat.hom_ext h,
      fun h ↦ congrArg ModuleCat.Hom.hom h⟩

/-- **The degenerate chains are the kernel of the idempotent `PInfty`.** -/
theorem mem_degenerateChains_iff {n : ℕ} (x : G _⦋n⦌) :
    x ∈ G.degenerateChains n ↔ (PInfty.f n : G _⦋n⦌ ⟶ G _⦋n⦌) x = 0 := by
  refine ⟨fun hx ↦ (G.degenerateChains_le_ker_iff _).2 (degeneraciesVanishPInfty_f G n) hx,
    fun hx ↦ ?_⟩
  -- `QInfty` followed by the quotient map vanishes, and `QInfty x = x`.
  have hQ := (degeneraciesVanish_iff_QInfty_f_comp
    (ModuleCat.ofHom (G.degenerateChains n).mkQ)).1
      ((G.degenerateChains_le_ker_iff _).1 (Submodule.ker_mkQ _).ge)
  have h := ConcreteCategory.congr_hom hQ x
  rw [ConcreteCategory.comp_apply, G.QInfty_f_apply_eq_self_of_PInfty_f_apply_eq_zero hx] at h
  exact (Submodule.Quotient.mk_eq_zero _).1 h

/-- **The degenerate chains are the image of the idempotent `QInfty`.** -/
theorem range_QInfty_f (n : ℕ) :
    LinearMap.range (QInfty.f n : G _⦋n⦌ ⟶ G _⦋n⦌).hom = G.degenerateChains n := by
  refine le_antisymm ?_ fun x hx ↦
    ⟨x, G.QInfty_f_apply_eq_self_of_PInfty_f_apply_eq_zero ((G.mem_degenerateChains_iff x).1 hx)⟩
  rintro _ ⟨x, rfl⟩
  rw [mem_degenerateChains_iff, ← ConcreteCategory.comp_apply, QInfty_f_comp_PInfty_f]
  simp

/-- The degenerate chains form a subcomplex of the alternating face map complex. -/
theorem d_mem_degenerateChains {n : ℕ} {x : G _⦋n + 1⦌} (hx : x ∈ G.degenerateChains (n + 1)) :
    K[G].d (n + 1) n x ∈ G.degenerateChains n := by
  rw [mem_degenerateChains_iff] at hx ⊢
  have h := ConcreteCategory.congr_hom ((PInfty (X := G)).comm (n + 1) n) x
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx, map_zero, eq_comm] at h

variable {G} in
/-- A map of simplicial modules preserves the degenerate chains. -/
theorem app_mem_degenerateChains {G' : SimplicialObject (ModuleCat.{u} R)} (f : G ⟶ G') {n : ℕ}
    {x : G _⦋n⦌} (hx : x ∈ G.degenerateChains n) :
    f.app (Opposite.op ⦋n⦌) x ∈ G'.degenerateChains n := by
  rw [mem_degenerateChains_iff] at hx ⊢
  have h := ConcreteCategory.congr_hom (PInfty_f_naturality n f) x
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx, map_zero] at h

/-! ### The quotient complex -/

/-- The differential induced on the quotients by the degenerate chains. -/
def normalizedQuotientD (n : ℕ) :
    (G _⦋n + 1⦌ ⧸ G.degenerateChains (n + 1)) →ₗ[R] (G _⦋n⦌ ⧸ G.degenerateChains n) :=
  (G.degenerateChains (n + 1)).mapQ (G.degenerateChains n) (K[G].d (n + 1) n).hom
    fun _ ↦ G.d_mem_degenerateChains

/-- The induced differential on the class of a chain. -/
@[simp]
theorem normalizedQuotientD_mk {n : ℕ} (x : G _⦋n + 1⦌) :
    G.normalizedQuotientD n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (K[G].d (n + 1) n x) :=
  (rfl)

/-- The induced differential squares to zero. -/
@[simp]
theorem normalizedQuotientD_comp_normalizedQuotientD (n : ℕ) :
    G.normalizedQuotientD n ∘ₗ G.normalizedQuotientD (n + 1) = 0 := by
  -- The composite is induced by the composite of the differentials of `K[G]`, which is zero.
  rw [normalizedQuotientD, normalizedQuotientD, ← Submodule.mapQ_comp]
  simp only [← ModuleCat.hom_comp, HomologicalComplex.d_comp_d, ModuleCat.hom_zero,
    Submodule.mapQ_zero]

/-- The **normalized chain complex** of a simplicial module, as the quotient of the alternating
face map complex by the degenerate chains. -/
def normalizedQuotientComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (G _⦋n⦌ ⧸ G.degenerateChains n))
    (fun n ↦ ModuleCat.ofHom (G.normalizedQuotientD n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, normalizedQuotientD_comp_normalizedQuotientD,
        ModuleCat.ofHom_zero]

/-- The term of degree `n` of the normalized complex is the quotient of the `n`-chains by the
degenerate ones. -/
def normalizedQuotientComplexXIso (n : ℕ) :
    G.normalizedQuotientComplex.X n ≅ ModuleCat.of R (G _⦋n⦌ ⧸ G.degenerateChains n) :=
  Iso.refl _

/-- Under the identifications of the terms, the differential of the normalized complex is the
induced one. -/
@[reassoc, elementwise]
theorem normalizedQuotientComplex_d (n : ℕ) :
    G.normalizedQuotientComplex.d (n + 1) n ≫ (G.normalizedQuotientComplexXIso n).hom =
      (G.normalizedQuotientComplexXIso (n + 1)).hom ≫
        ModuleCat.ofHom (G.normalizedQuotientD n) := by
  simp [normalizedQuotientComplex, normalizedQuotientComplexXIso]

/-- The quotient map from the alternating face map complex to the normalized complex. -/
def normalizedQuotientComplexπ : K[G] ⟶ G.normalizedQuotientComplex where
  f n := ModuleCat.ofHom (G.degenerateChains n).mkQ ≫ (G.normalizedQuotientComplexXIso n).inv
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [← cancel_mono (G.normalizedQuotientComplexXIso j).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, normalizedQuotientComplex_d,
      Iso.inv_hom_id_assoc]
    exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ G.normalizedQuotientD_mk x

/-- In each degree the quotient map is the quotient map of modules. -/
@[reassoc (attr := simp)]
theorem normalizedQuotientComplexπ_f_comp_XIso_hom (n : ℕ) :
    G.normalizedQuotientComplexπ.f n ≫ (G.normalizedQuotientComplexXIso n).hom =
      ModuleCat.ofHom (G.degenerateChains n).mkQ := by
  simp only [normalizedQuotientComplexπ, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- In each degree the quotient map sends a chain to its class. The equation of maps
`normalizedQuotientComplexπ_f_comp_XIso_hom` is the `simp` form. -/
theorem normalizedQuotientComplexπ_f_apply {n : ℕ} (x : G _⦋n⦌) :
    (G.normalizedQuotientComplexXIso n).hom (G.normalizedQuotientComplexπ.f n x) =
      Submodule.Quotient.mk x := by
  have h := ConcreteCategory.congr_hom (G.normalizedQuotientComplexπ_f_comp_XIso_hom n) x
  rwa [ConcreteCategory.comp_apply, ModuleCat.ofHom_apply, Submodule.mkQ_apply] at h

/-- The quotient map onto the normalized complex is surjective in each degree. -/
theorem normalizedQuotientComplexπ_f_surjective (n : ℕ) :
    Function.Surjective (G.normalizedQuotientComplexπ.f n) := fun y ↦ by
  obtain ⟨x, hx⟩ :=
    (G.degenerateChains n).mkQ_surjective ((G.normalizedQuotientComplexXIso n).hom y)
  refine ⟨x, (G.normalizedQuotientComplexXIso n).toLinearEquiv.injective ?_⟩
  rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply, normalizedQuotientComplexπ_f_apply, ← hx,
    Submodule.mkQ_apply]

/-- In each degree the quotient map onto the normalized complex is an epimorphism. -/
instance epi_normalizedQuotientComplexπ_f (n : ℕ) : Epi (G.normalizedQuotientComplexπ.f n) :=
  (ModuleCat.epi_iff_surjective _).2 (G.normalizedQuotientComplexπ_f_surjective n)

/-- The quotient map onto the normalized complex is an epimorphism. -/
instance epi_normalizedQuotientComplexπ : Epi G.normalizedQuotientComplexπ :=
  HomologicalComplex.epi_of_epi_f _ fun _ ↦ inferInstance

/-- A chain maps to zero in the normalized complex exactly when it is degenerate. -/
theorem normalizedQuotientComplexπ_f_eq_zero_iff {n : ℕ} (x : G _⦋n⦌) :
    G.normalizedQuotientComplexπ.f n x = 0 ↔ x ∈ G.degenerateChains n := by
  rw [← (G.normalizedQuotientComplexXIso n).toLinearEquiv.map_eq_zero_iff,
    Iso.toLinearEquiv_apply, normalizedQuotientComplexπ_f_apply, Submodule.Quotient.mk_eq_zero]

/-- The quotient map onto the normalized complex is an isomorphism in degree `n` exactly when there
are no nonzero degenerate `n`-chains. -/
theorem isIso_normalizedQuotientComplexπ_f_iff {n : ℕ} :
    IsIso (G.normalizedQuotientComplexπ.f n) ↔ G.degenerateChains n = ⊥ := by
  have hker : LinearMap.ker (G.normalizedQuotientComplexπ.f n).hom = G.degenerateChains n :=
    Submodule.ext fun x ↦ G.normalizedQuotientComplexπ_f_eq_zero_iff x
  rw [ConcreteCategory.isIso_iff_bijective, Function.Bijective,
    and_iff_left (G.normalizedQuotientComplexπ_f_surjective n), ← hker]
  exact LinearMap.ker_eq_bot.symm

/-- The normalized complex vanishes in degree `n` exactly when every `n`-chain is degenerate. -/
theorem isZero_normalizedQuotientComplex_X_iff {n : ℕ} :
    Limits.IsZero (G.normalizedQuotientComplex.X n) ↔ G.degenerateChains n = ⊤ := by
  rw [(G.normalizedQuotientComplexXIso n).isZero_iff, ModuleCat.isZero_iff_subsingleton]
  exact Submodule.Quotient.subsingleton_iff

/-! ### Descending chain maps to the normalized complex -/

section Desc

variable {D : ChainComplex (ModuleCat.{u} R) ℕ} (ψ : K[G] ⟶ D)
  (hψ : ∀ n, G.degenerateChains n ≤ LinearMap.ker (ψ.f n).hom)

/-- A chain map out of the alternating face map complex that vanishes on the degenerate chains
descends to the normalized complex. -/
def normalizedQuotientComplexDesc : G.normalizedQuotientComplex ⟶ D where
  f n := (G.normalizedQuotientComplexXIso n).hom ≫
    ModuleCat.ofHom ((G.degenerateChains n).liftQ (ψ.f n).hom (hψ n))
  comm' i j _ := by
    -- Both composites are determined by their composites with the epimorphism `π.f i`, which
    -- reduce to the two sides of the chain map equation of `ψ`.
    have h (n : ℕ) : G.normalizedQuotientComplexπ.f n ≫ ((G.normalizedQuotientComplexXIso n).hom ≫
        ModuleCat.ofHom ((G.degenerateChains n).liftQ (ψ.f n).hom (hψ n))) = ψ.f n := by
      simp [← ModuleCat.ofHom_comp]
    rw [← cancel_epi (G.normalizedQuotientComplexπ.f i), ← Category.assoc, h i, ψ.comm,
      G.normalizedQuotientComplexπ.comm_assoc, h]

/-- The descended chain map, composed with the quotient map, is the original chain map. -/
@[reassoc (attr := simp)]
theorem normalizedQuotientComplexπ_comp_desc :
    G.normalizedQuotientComplexπ ≫ G.normalizedQuotientComplexDesc ψ hψ = ψ := by
  ext n : 1
  simp [normalizedQuotientComplexDesc, ← ModuleCat.ofHom_comp]

/-- In each degree the descended chain map is the map induced on the quotient. -/
@[simp]
theorem normalizedQuotientComplexDesc_f (n : ℕ) :
    (G.normalizedQuotientComplexDesc ψ hψ).f n = (G.normalizedQuotientComplexXIso n).hom ≫
      ModuleCat.ofHom ((G.degenerateChains n).liftQ (ψ.f n).hom (hψ n)) :=
  (rfl)

end Desc

/-! ### The homotopy equivalence -/

/-- The idempotent `PInfty`, descended to the quotient by its kernel, the degenerate chains. -/
def normalizedQuotientComplexSection : G.normalizedQuotientComplex ⟶ K[G] :=
  G.normalizedQuotientComplexDesc PInfty fun n ↦
    (G.degenerateChains_le_ker_iff _).2 (degeneraciesVanishPInfty_f G n)

/-- The quotient map followed by the descended idempotent is `PInfty`. -/
@[reassoc (attr := simp)]
theorem normalizedQuotientComplexπ_comp_section :
    G.normalizedQuotientComplexπ ≫ G.normalizedQuotientComplexSection = PInfty :=
  G.normalizedQuotientComplexπ_comp_desc _ _

/-- The descended idempotent is a section of the quotient map. -/
@[reassoc (attr := simp)]
theorem normalizedQuotientComplexSection_comp_π :
    G.normalizedQuotientComplexSection ≫ G.normalizedQuotientComplexπ = 𝟙 _ := by
  rw [← cancel_epi G.normalizedQuotientComplexπ, normalizedQuotientComplexπ_comp_section_assoc,
    Category.comp_id]
  -- `PInfty` is the identity modulo the image of `QInfty`.
  have hQ : QInfty ≫ G.normalizedQuotientComplexπ = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact (G.normalizedQuotientComplexπ_f_eq_zero_iff _).2
      (G.range_QInfty_f n ▸ LinearMap.mem_range_self _ x)
  have h := PInfty_add_QInfty (X := G) =≫ G.normalizedQuotientComplexπ
  rwa [Preadditive.add_comp, hQ, add_zero, Category.id_comp] at h

/-- **The normalization theorem for simplicial modules, for the quotient by the degenerate chains**:
the quotient map is a homotopy equivalence, with homotopy inverse the descended idempotent
`PInfty`. -/
def homotopyEquivNormalizedQuotientComplex : HomotopyEquiv K[G] G.normalizedQuotientComplex where
  hom := G.normalizedQuotientComplexπ
  inv := G.normalizedQuotientComplexSection
  homotopyHomInvId :=
    (Homotopy.ofEq G.normalizedQuotientComplexπ_comp_section).trans (homotopyPInftyToId G)
  homotopyInvHomId := Homotopy.ofEq G.normalizedQuotientComplexSection_comp_π

/-- The homotopy equivalence of the normalization theorem is the quotient map. -/
@[simp]
theorem homotopyEquivNormalizedQuotientComplex_hom :
    G.homotopyEquivNormalizedQuotientComplex.hom = G.normalizedQuotientComplexπ :=
  (rfl)

/-- The homotopy inverse of the quotient map is the descended idempotent. -/
@[simp]
theorem homotopyEquivNormalizedQuotientComplex_inv :
    G.homotopyEquivNormalizedQuotientComplex.inv = G.normalizedQuotientComplexSection :=
  (rfl)

/-- The quotient map onto the normalized complex is a quasi-isomorphism. -/
instance quasiIso_normalizedQuotientComplexπ : QuasiIso G.normalizedQuotientComplexπ :=
  G.homotopyEquivNormalizedQuotientComplex.quasiIso_hom

/-- **The complex of degenerate chains is acyclic.** A degenerate chain which is a cycle is a
boundary. In degree zero there are no nonzero degenerate chains. -/
theorem exists_d_eq_of_mem_degenerateChains {n : ℕ} {x : G _⦋n + 1⦌}
    (hx : x ∈ G.degenerateChains (n + 1)) (hd : K[G].d (n + 1) n x = 0) :
    ∃ y, K[G].d (n + 2) (n + 1) y = x := by
  -- The idempotent `PInfty` vanishes on `x`, and it is homotopic to the identity.
  have h := ConcreteCategory.congr_hom ((homotopyPInftyToId G).comm (n + 1)) x
  rw [(G.mem_degenerateChains_iff x).1 hx, Homotopy.dNext_succ_chainComplex,
    Homotopy.prevD_chainComplex, HomologicalComplex.id_f] at h
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply, hd, map_zero, zero_add,
    ModuleCat.id_apply] at h
  exact ⟨-(homotopyPInftyToId G).hom (n + 1) (n + 2) x, by
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_right h.symm⟩

/-! ### Functoriality -/

section Functoriality

variable {G} {G' G'' : SimplicialObject (ModuleCat.{u} R)}

/-- The map of normalized complexes induced by a map of simplicial modules. -/
def normalizedQuotientComplexMap (f : G ⟶ G') :
    G.normalizedQuotientComplex ⟶ G'.normalizedQuotientComplex :=
  G.normalizedQuotientComplexDesc
    ((alternatingFaceMapComplex (ModuleCat R)).map f ≫ G'.normalizedQuotientComplexπ)
    fun n x hx ↦ by
      simpa using (G'.normalizedQuotientComplexπ_f_eq_zero_iff _).2 (app_mem_degenerateChains f hx)

/-- The quotient map onto the normalized complex is natural. -/
@[reassoc]
theorem normalizedQuotientComplexπ_naturality (f : G ⟶ G') :
    (alternatingFaceMapComplex (ModuleCat R)).map f ≫ G'.normalizedQuotientComplexπ =
      G.normalizedQuotientComplexπ ≫ normalizedQuotientComplexMap f :=
  (G.normalizedQuotientComplexπ_comp_desc _ _).symm

/-- In each degree the induced map of normalized complexes is the map induced on the quotients. -/
@[reassoc (attr := simp)]
theorem normalizedQuotientComplexMap_f_comp_XIso_hom (f : G ⟶ G') (n : ℕ) :
    (normalizedQuotientComplexMap f).f n ≫ (G'.normalizedQuotientComplexXIso n).hom =
      (G.normalizedQuotientComplexXIso n).hom ≫ ModuleCat.ofHom
        ((G.degenerateChains n).mapQ (G'.degenerateChains n) (f.app (Opposite.op ⦋n⦌)).hom
          fun _ ↦ app_mem_degenerateChains f) := by
  rw [← cancel_epi (G.normalizedQuotientComplexπ.f n), ← HomologicalComplex.comp_f_assoc,
    ← normalizedQuotientComplexπ_naturality]
  ext x
  simp

/-- The identity induces the identity of the normalized complex. -/
@[simp]
theorem normalizedQuotientComplexMap_id : normalizedQuotientComplexMap (𝟙 G) = 𝟙 _ := by
  rw [← cancel_epi G.normalizedQuotientComplexπ, ← normalizedQuotientComplexπ_naturality,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The induced maps of normalized complexes are compatible with composition. -/
@[reassoc]
theorem normalizedQuotientComplexMap_comp (f : G ⟶ G') (g : G' ⟶ G'') :
    normalizedQuotientComplexMap (f ≫ g) =
      normalizedQuotientComplexMap f ≫ normalizedQuotientComplexMap g := by
  rw [← cancel_epi G.normalizedQuotientComplexπ, ← normalizedQuotientComplexπ_naturality,
    ← normalizedQuotientComplexπ_naturality_assoc, ← normalizedQuotientComplexπ_naturality,
    Functor.map_comp, Category.assoc]

/-- The homotopy inverse of the quotient map is natural. -/
@[reassoc]
theorem normalizedQuotientComplexSection_naturality (f : G ⟶ G') :
    normalizedQuotientComplexMap f ≫ G'.normalizedQuotientComplexSection =
      G.normalizedQuotientComplexSection ≫ (alternatingFaceMapComplex (ModuleCat R)).map f := by
  rw [← cancel_epi G.normalizedQuotientComplexπ, ← normalizedQuotientComplexπ_naturality_assoc,
    normalizedQuotientComplexπ_comp_section, normalizedQuotientComplexπ_comp_section_assoc]
  exact (natTransPInfty (ModuleCat R)).naturality f

end Functoriality

end CategoryTheory.SimplicialObject
