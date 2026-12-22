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
* `CategoryTheory.SimplicialObject.homotopyEquivNormalizedQuotientComplex`: the homotopy
  equivalence whose underlying map is the quotient map.
* `CategoryTheory.SimplicialObject.normalizedQuotientComplexMap`: functoriality in `G`.

## Main results

* `CategoryTheory.SimplicialObject.range_QInfty_f`,
  `CategoryTheory.SimplicialObject.mem_degenerateChains_iff`: the degenerate chains are the image of
  `QInfty` and the kernel of `PInfty`.
* `CategoryTheory.SimplicialObject.quasiIso_normalizedQuotientComplexπ`: the quotient map is a
  quasi-isomorphism.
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

private theorem QInfty_f_apply_eq_self_of_PInfty_f_apply_eq_zero {n : ℕ} {x : G _⦋n⦌}
    (hx : (PInfty.f n : G _⦋n⦌ ⟶ G _⦋n⦌) x = 0) : (QInfty.f n : G _⦋n⦌ ⟶ G _⦋n⦌) x = x := by
  have h := ConcreteCategory.congr_hom (PInfty_f_add_QInfty_f (X := G) n) x
  simpa [hx] using h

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
  refine Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ ?_
  have h : K[G].d (n + 1) n (K[G].d (n + 1 + 1) (n + 1) x) = 0 := by
    rw [← ConcreteCategory.comp_apply, K[G].d_comp_d]
    simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, normalizedQuotientD_mk,
    normalizedQuotientD_mk, h, Submodule.Quotient.mk_zero, LinearMap.zero_comp,
    LinearMap.zero_apply]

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

/-- The quotient map onto the normalized complex is an epimorphism. -/
instance epi_normalizedQuotientComplexπ : Epi G.normalizedQuotientComplexπ :=
  HomologicalComplex.epi_of_epi_f _ fun n ↦
    (ModuleCat.epi_iff_surjective _).2 (G.normalizedQuotientComplexπ_f_surjective n)

/-- A chain maps to zero in the normalized complex exactly when it is degenerate. -/
theorem normalizedQuotientComplexπ_f_eq_zero_iff {n : ℕ} (x : G _⦋n⦌) :
    G.normalizedQuotientComplexπ.f n x = 0 ↔ x ∈ G.degenerateChains n := by
  rw [← (G.normalizedQuotientComplexXIso n).toLinearEquiv.map_eq_zero_iff,
    Iso.toLinearEquiv_apply, normalizedQuotientComplexπ_f_apply, Submodule.Quotient.mk_eq_zero]

/-! ### The homotopy equivalence -/

/-- The idempotent `PInfty`, descended to the quotient by its kernel, the degenerate chains. -/
def normalizedQuotientComplexSection : G.normalizedQuotientComplex ⟶ K[G] where
  f n := (G.normalizedQuotientComplexXIso n).hom ≫ ModuleCat.ofHom
    ((G.degenerateChains n).liftQ (PInfty.f n : G _⦋n⦌ ⟶ G _⦋n⦌).hom
      ((G.degenerateChains_le_ker_iff _).2 (degeneraciesVanishPInfty_f G n)))
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [normalizedQuotientComplex_d_assoc, Category.assoc]
    congr 1
    refine ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ ?_
    have h := ConcreteCategory.congr_hom ((PInfty (X := G)).comm (j + 1) j) x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      Submodule.mkQ_apply, normalizedQuotientD_mk, Submodule.liftQ_apply]
    exact h

/-- The quotient map followed by the descended idempotent is `PInfty`. -/
@[reassoc (attr := simp)]
theorem normalizedQuotientComplexπ_comp_section :
    G.normalizedQuotientComplexπ ≫ G.normalizedQuotientComplexSection = PInfty := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [HomologicalComplex.comp_f, normalizedQuotientComplexSection,
    normalizedQuotientComplexπ_f_comp_XIso_hom_assoc, ← ModuleCat.ofHom_comp, Submodule.liftQ_mkQ,
    ModuleCat.ofHom_hom]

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

/-! ### Functoriality -/

section Functoriality

variable {G} {G' G'' : SimplicialObject (ModuleCat.{u} R)}

/-- The map of normalized complexes induced by a map of simplicial modules. -/
def normalizedQuotientComplexMap (f : G ⟶ G') :
    G.normalizedQuotientComplex ⟶ G'.normalizedQuotientComplex where
  f n := (G.normalizedQuotientComplexXIso n).hom ≫ ModuleCat.ofHom
    ((G.degenerateChains n).mapQ (G'.degenerateChains n) (f.app (Opposite.op ⦋n⦌)).hom
      fun _ ↦ app_mem_degenerateChains f) ≫ (G'.normalizedQuotientComplexXIso n).inv
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [← cancel_mono (G'.normalizedQuotientComplexXIso j).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, normalizedQuotientComplex_d,
      Iso.inv_hom_id_assoc, normalizedQuotientComplex_d_assoc]
    congr 1
    refine ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ ?_
    have h := ConcreteCategory.congr_hom
      (((alternatingFaceMapComplex (ModuleCat R)).map f).comm (j + 1) j) x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, alternatingFaceMapComplex_map_f,
      alternatingFaceMapComplex_map_f] at h
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      Submodule.mkQ_apply, normalizedQuotientD_mk, Submodule.mapQ_apply]
    exact congrArg Submodule.Quotient.mk h

/-- In each degree the induced map of normalized complexes is the map induced on the quotients. -/
@[reassoc (attr := simp)]
theorem normalizedQuotientComplexMap_f_comp_XIso_hom (f : G ⟶ G') (n : ℕ) :
    (normalizedQuotientComplexMap f).f n ≫ (G'.normalizedQuotientComplexXIso n).hom =
      (G.normalizedQuotientComplexXIso n).hom ≫ ModuleCat.ofHom
        ((G.degenerateChains n).mapQ (G'.degenerateChains n) (f.app (Opposite.op ⦋n⦌)).hom
          fun _ ↦ app_mem_degenerateChains f) := by
  simp only [normalizedQuotientComplexMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The quotient map onto the normalized complex is natural. -/
@[reassoc]
theorem normalizedQuotientComplexπ_naturality (f : G ⟶ G') :
    (alternatingFaceMapComplex (ModuleCat R)).map f ≫ G'.normalizedQuotientComplexπ =
      G.normalizedQuotientComplexπ ≫ normalizedQuotientComplexMap f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [← cancel_mono (G'.normalizedQuotientComplexXIso n).hom, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    normalizedQuotientComplexπ_f_comp_XIso_hom, normalizedQuotientComplexMap_f_comp_XIso_hom,
    normalizedQuotientComplexπ_f_comp_XIso_hom_assoc, alternatingFaceMapComplex_map_f,
    ← ModuleCat.ofHom_comp, Submodule.mapQ_mkQ, ModuleCat.ofHom_comp, ModuleCat.ofHom_hom]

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
