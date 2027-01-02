/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Chain
public import TauCeti.AlgebraicGeometry.LocalModel.Naive.GenericFiber
public import TauCeti.AlgebraicGeometry.LocalModel.Naive.PeriodicSystem
public import TauCeti.Algebra.CentralSimple.SemisimpleSplitting

import TauCeti.Algebra.Matrix.Pi
import TauCeti.LinearAlgebra.Matrix.Module.Pi
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Span

/-!
# The generic fibre of the naive local model of an EL datum

Let `(B, V, O_B, 𝓛)` be an EL datum over `O`, where `B` is an algebra over a finite extension `F`
of `K`. Let `R` be an `O`-algebra and `L` a field over `R` and `K` which splits `B`: it splits the
extension `F / K`, and the `F`-algebra `B` along every `K`-embedding `σ : F → L`. In the
applications `K` is a `p`-adic field with ring of integers `O`, the algebra `B` is central simple
over `F`, the ring `R` is the ring of integers of the reflex field, and `L` is an extension of the
reflex field.

The naive local model over `R` is the one of the standard system `Λ ↦ R ⊗ Λ`
(`TauCeti.ELDatum.PeriodicSystem.naiveModelDatum`), with the determinant polynomial of a finite
module `V₁` over `L ⊗ B`, the weight space of the minuscule cocharacter. It is taken for a finite
family of lattices `Λ i` with `V = K ⊗ Λ i`, such as free ones, and for a finite family of elements
`b k` which generate `O_B` as an `O`-module. This file proves that its fibre over `L` is smooth and,
if there is at least one lattice `Λ i` and `B` is not zero, that it is a product of Grassmannians
indexed by the embeddings `σ`. Without lattices the model is the base.

* Over `L` all the modules `R ⊗ Λ` become `L ⊗ V`, on which the maps of the system are
  multiplication by units of `B`.
* The algebra `L ⊗ B` is the product over `σ` of matrix algebras of size `deg B`, and `L ⊗ V` is the
  product over `σ` of `deg B` copies of one space `L ^ r`, where `deg B * r = dim_F V`.
* In the same way `V₁` is the product over `σ` of `deg B` copies of spaces `L ^ d σ`, and
  `deg B * d σ` is the dimension of the subspace of `V₁` on which `F` acts through `σ`.

So the base change of the datum to `L` is split in the sense of
`TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplit`. This, like the smoothness of the fibre, needs
neither a lattice `Λ i` nor `B ≠ 0`. With both of these assumptions the fibre is the product over
`σ` of the Grassmannians of quotients of `L ^ r` of rank `d σ`. This is the convention of the naive
local model, whose points are quotients of the lattices, and `V₁` has the determinant polynomial of
these quotients.

The embeddings are numbered by an equivalence `ε : Fin s ≃ (F →ₐ[K] L)`.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.isSplit_baseChange_naiveModelDatum`: a criterion for the datum of
  a periodic system to become split.
* `TauCeti.ELDatum.exists_isSplit_naiveModelDatum_standard`: the datum becomes split over `L`.
* `TauCeti.ELDatum.exists_isPullback_naiveModelDatum_standard`: if there is at least one
  lattice `Λ i` and `B` is not zero, the fibre over `L` is a product of Grassmannians.
* `TauCeti.ELDatum.smooth_pullback_snd_naiveModelDatum_standard`: the fibre over `L` is smooth.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), 3.23 and Definition 3.27.
* G. Pappas, M. Rapoport, U. Smithling, *Local models of Shimura varieties, I. Geometry and
  combinatorics*, Handbook of moduli III (2013), for naive local models and their generic fibres.
-/

public section

universe u

open CategoryTheory Limits TensorProduct _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Matrix.Module

namespace TauCeti.ELDatum

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] (D : ELDatum O K B V)

/-- **Splitting the datum of a periodic system.** Let `P` be a periodic system over `R` and `L` an
`R`-algebra. Suppose that the modules `L ⊗ P.obj (Λ i)` have coordinates `q i` in which the elements
`b k` of `O_B` act through a family `ρ` spanning a product of matrix algebras of the same size, and
the maps of the system act as units of this product. If the determinant polynomial `p` becomes
`∏ j, det (∑ k, X k • ρ k j) ^ d j` over `L`, the base change to `L` of the datum `naiveModelDatum`,
with quotients of rank `∑ j, card m * d j`, is split. -/
theorem PeriodicSystem.isSplit_baseChange_naiveModelDatum {D : ELDatum O K B V} {R L W : Type u}
    [CommRing R] [Algebra O R] [CommRing L] [Algebra R L] [AddCommGroup W] [Module L W]
    {P : D.PeriodicSystem R} {M : Type u} [AddCommGroup M] [Module R M] {n s : ℕ} {κ m : Type*}
    [Fintype κ] [Fintype m] [DecidableEq m] {Λ : Fin n → D.Lattice}
    (c : ∀ i, P.obj (Λ i) ≃ₗ[R] M) {b : κ → D.order} {p : MvPolynomial κ R}
    {q : ∀ i, L ⊗[R] P.obj (Λ i) ≃ₗ[L] (Fin s → m → W)} {ρ : κ → Fin s → Matrix m m L}
    {d : Fin s → ℕ} (hρ : Submodule.span L (Set.range ρ) = ⊤)
    (hact : ∀ i k x, q i ((P.action (Λ i) (b k)).baseChange L x) = ρ k • q i x)
    (hmap : ∀ (g : D.normalizer) (i j : Fin n) (h : g • Λ i ≤ Λ j),
      ∃ u : (Fin s → Matrix m m L)ˣ, ∀ x,
        q j ((P.map g h).baseChange L x) = (u : Fin s → Matrix m m L) • q i x)
    (hp : p.map (algebraMap R L) =
      ∏ j, (∑ k, (MvPolynomial.X k : MvPolynomial κ L) • (ρ k j).map MvPolynomial.C).det ^ d j) :
    ((P.naiveModelDatum Λ c b (∑ j, Fintype.card m * d j) p).baseChange L).IsSplit
      (fun i ↦ (c i).symm.baseChange R L _ _ ≪≫ₗ q i) ρ d := by
  have hc {i j : Fin n} (f : P.obj (Λ i) →ₗ[R] P.obj (Λ j)) (x : L ⊗[R] M) :
      (c j).symm.baseChange R L _ _
        (((c j).toLinearMap ∘ₗ f ∘ₗ (c i).symm.toLinearMap).baseChange L x) =
        f.baseChange L ((c i).symm.baseChange R L _ _ x) := by
    induction x with
    | tmul x m => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hconj (i : Fin n) (k : κ) : (c i).conj (P.action (Λ i) (b k)) =
      (c i).toLinearMap ∘ₗ P.action (Λ i) (b k) ∘ₗ (c i).symm.toLinearMap := by
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc]
  refine ⟨hρ, fun i k x ↦ ?_, fun a ↦ ?_, fun i j ↦ ?_, rfl, hp⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
    dsimp only [NaiveModelDatum.baseChange, naiveModelDatum]
    rw [hconj, hc, hact]
  · obtain ⟨u, hu⟩ := hmap a.val.2.2 a.val.1 a.val.2.1 a.property
    exact ⟨u, fun x ↦ by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hc, hu]⟩
  · -- Two lattices of the chain are comparable, and an inclusion is the map lying over `1`.
    rcases le_total (Λ i) (Λ j) with h | h
    · exact .rel _ _ ⟨⟨(i, j, 1), (one_smul _ _).trans_le h⟩, rfl, rfl⟩
    · exact .symm _ _ (.rel _ _ ⟨⟨(j, i, 1), (one_smul _ _).trans_le h⟩, rfl, rfl⟩)

variable {F : Type*} [Field F] [Algebra K F] [Algebra F B] [IsScalarTower K F B] [Module F V]
  [IsScalarTower F B V] [IsScalarTower K B V]
  {R L : Type u} [CommRing R] [Algebra O R] [Field L] [Algebra O L] [Algebra K L] [Algebra R L]
  [IsScalarTower O K L] [IsScalarTower O R L] [Algebra.IsFiniteSplit L (L ⊗[K] F)]
  {M : Type u} [AddCommGroup M] [Module R M] {n s : ℕ} {κ : Type*} [Fintype κ]
  {V₁ : Type*} [AddCommGroup V₁] [Module L V₁] [Module.Finite L V₁]

/-- **The naive local model datum of an EL datum becomes split over a splitting field.** Suppose
that the field `L` splits the extension `F / K` and the `F`-algebra `B` along every embedding
`σ : F → L`. Let `V` be the scalar extension of each of the lattices `Λ i`, for instance let them be
free over `O` (`Submodule.isBaseChange_subtype`). Let the `b k` generate `O_B` as an `O`-module, and
let the image of `p` in `L` be the determinant polynomial of a finite
representation `θ` of `L ⊗ B` on `V₁`.

Then the base change to `L` of the datum of the standard system, with quotients of rank `dim V₁`,
is split. The multiplicity space is `L ^ r` with `deg B * r = dim_F V`, and `deg B` times the rank
`d j` is the dimension of the subspace of `V₁` on which `F` acts through the `j`th embedding. -/
theorem exists_isSplit_naiveModelDatum_standard
    (hB : ∀ σ : F →ₐ[K] L, let _ := σ.toRingHom.toAlgebra; Algebra.IsSplittingField F B L)
    (Λ : Fin n → D.Lattice) (hΛ : ∀ i, IsBaseChange K (Λ i).toSubmodule.subtype)
    (c : ∀ i, (D.standard R).obj (Λ i) ≃ₗ[R] M) {b : κ → D.order}
    (hb : Submodule.span O (Set.range b) = ⊤) (θ : L ⊗[K] B →ₐ[L] Module.End L V₁)
    {p : MvPolynomial κ R}
    (hp : p.map (algebraMap R L) = LinearMap.projectiveDetPoly fun k ↦ θ (1 ⊗ₜ (b k : B)))
    (ε : Fin s ≃ (F →ₐ[K] L)) :
    ∃ (r : ℕ) (d : Fin s → ℕ)
      (e : Fin n → L ⊗[R] M ≃ₗ[L] (Fin s → Fin (Algebra.deg F B) → Fin r → L))
      (ρ : κ → Fin s → Matrix (Fin (Algebra.deg F B)) (Fin (Algebra.deg F B)) L),
      Algebra.deg F B * r = Module.finrank F V ∧
      (∀ j, Algebra.deg F B * d j =
        Module.finrank L ↥(⨅ a : F, (θ (1 ⊗ₜ algebraMap F B a)).eigenspace (ε j a))) ∧
      (((D.standard R).naiveModelDatum Λ c b (Module.finrank L V₁) p).baseChange L).IsSplit
        e ρ d := by
  have : Module.Finite K V :=
    have ⟨Λ₀⟩ := (inferInstance : Nonempty D.Lattice)
    .of_isFullLattice Λ₀.toSubmodule
  obtain ⟨Φ, hΦ⟩ := Algebra.exists_algEquiv_pi_matrix (K := K) hB
  obtain ⟨r, hr, E, hE⟩ := Algebra.exists_linearEquiv_pi_tensorProduct Φ hΦ V
  have := Finite.of_equiv _ ε
  have := Fintype.ofFinite (F →ₐ[K] L)
  obtain ⟨d, E₁, hE₁, hd⟩ := Matrix.Module.exists_linearEquiv_pi_of_algEquiv Φ θ
    (z := fun a : F ↦ 1 ⊗ₜ algebraMap F B a) (χ := fun σ : F →ₐ[K] L ↦ σ) DFunLike.coe_injective
    fun a σ ↦ by simp [hΦ]
  -- Number the embeddings by `ε`, in the algebra and in `L ⊗ V`.
  let Ψ : L ⊗[K] B ≃ₐ[L] (Fin s → Matrix (Fin (Algebra.deg F B)) (Fin (Algebra.deg F B)) L) :=
    Φ.trans (AlgEquiv.piCongrLeft' L _ ε.symm)
  let E' : L ⊗[K] V ≃ₗ[L] (Fin s → Fin (Algebra.deg F B) → Fin r → L) :=
    E ≪≫ₗ LinearEquiv.piCongrLeft' L _ ε.symm
  have hE' (t : B) (x : L ⊗[K] V) :
      E' ((Algebra.lsmul K K V t).baseChange L x) = Ψ (1 ⊗ₜ t) • E' x := by
    ext j
    simp [E', Ψ, hE]
  have hΨ (t : B) (j : Fin s) : Ψ (1 ⊗ₜ t) j = Φ (1 ⊗ₜ t) (ε j) := by
    simp [Ψ]
  -- An element of the normalizer acts on the coordinates as a unit of the product.
  let ψ : B →* (Fin s → Matrix (Fin (Algebra.deg F B)) (Fin (Algebra.deg F B)) L) :=
    (Ψ : L ⊗[K] B →* _).comp (Algebra.TensorProduct.includeRight : B →ₐ[K] L ⊗[K] B)
  have hψ (g : Bˣ) : (Units.map ψ g).val = Ψ (1 ⊗ₜ (g : B)) := by
    simp [ψ]
  have hspan : Submodule.span L (Set.range fun k ↦ Ψ (1 ⊗ₜ (b k : B))) = ⊤ := by
    -- The elements of `D.order` are by definition those of its underlying submodule.
    have h := congrArg (Submodule.map Ψ.toLinearMap)
      (Submodule.span_range_one_tmul_eq_top (S := Subalgebra.toSubmodule D.order) L
        D.isMaximalOrder.isOrder.span_eq_top hb)
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top] at h
    exact h.trans (LinearMap.range_eq_top.2 Ψ.surjective)
  have hrank : Module.finrank L V₁ = ∑ j, Fintype.card (Fin (Algebra.deg F B)) * d (ε j) := by
    rw [ε.sum_comp fun σ ↦ Fintype.card (Fin (Algebra.deg F B)) * d σ, E₁.finrank_eq]
    simp [Module.finrank_pi_fintype]
  rw [hrank]
  refine ⟨r, d ∘ ε, _, _, hr, fun j ↦ by simpa using hd (ε j),
    PeriodicSystem.isSplit_baseChange_naiveModelDatum c
      (q := fun i ↦ D.standardBaseChangeEquiv L (Λ i) (hΛ i) ≪≫ₗ E') hspan
      (fun i k x ↦ by
        simp only [LinearEquiv.trans_apply, D.standardBaseChangeEquiv_action, hE'])
      (fun g i j h ↦ ⟨Units.map ψ g, fun x ↦ by
        simp only [hψ, LinearEquiv.trans_apply, D.standardBaseChangeEquiv_map (hΛ i) (hΛ j),
          hE']⟩) ?_⟩
  refine hp.trans ((LinearMap.projectiveDetPoly_eq_prod_of_linearEquiv_pi_matrix
    (d := d) (fun σ q ↦ by simp) E₁
    (ρ := fun k ↦ Φ (1 ⊗ₜ (b k : B))) fun k x ↦ hE₁ _ x).trans ?_)
  simp only [hΨ]
  exact (ε.prod_comp fun σ ↦ (∑ k, (MvPolynomial.X k : MvPolynomial κ L) •
    (Φ (1 ⊗ₜ (b k : B)) σ).map MvPolynomial.C).det ^ d σ).symm

/-- **The generic fibre of the naive local model of an EL datum.** Under the assumptions of
`exists_isSplit_naiveModelDatum_standard`, if there is at least one lattice `Λ i` and `B` is not
zero, the fibre product of the naive local model with `Spec L` over `Spec R` is the product over the
embeddings of `F` in `L` of the Grassmannians of quotients of `L ^ r` of rank `d j`. -/
theorem exists_isPullback_naiveModelDatum_standard [NeZero n] [Nontrivial B]
    (hB : ∀ σ : F →ₐ[K] L, let _ := σ.toRingHom.toAlgebra; Algebra.IsSplittingField F B L)
    (Λ : Fin n → D.Lattice) (hΛ : ∀ i, IsBaseChange K (Λ i).toSubmodule.subtype)
    (c : ∀ i, (D.standard R).obj (Λ i) ≃ₗ[R] M) {b : κ → D.order}
    (hb : Submodule.span O (Set.range b) = ⊤) (θ : L ⊗[K] B →ₐ[L] Module.End L V₁)
    {p : MvPolynomial κ R}
    (hp : p.map (algebraMap R L) = LinearMap.projectiveDetPoly fun k ↦ θ (1 ⊗ₜ (b k : B)))
    (ε : Fin s ≃ (F →ₐ[K] L)) :
    ∃ (r : ℕ) (d : Fin s → ℕ)
      (f : (flagGrassmannianProduct L (Fin r → L) d).left ⟶
        ((D.standard R).naiveModelDatum Λ c b (Module.finrank L V₁) p).scheme.left),
      Algebra.deg F B * r = Module.finrank F V ∧
      (∀ j, Algebra.deg F B * d j =
        Module.finrank L ↥(⨅ a : F, (θ (1 ⊗ₜ algebraMap F B a)).eigenspace (ε j a))) ∧
      IsPullback f (flagGrassmannianProduct L (Fin r → L) d).hom
        ((D.standard R).naiveModelDatum Λ c b (Module.finrank L V₁) p).scheme.hom
        (Spec.algebraMap R L) := by
  obtain ⟨r, d, e, ρ, hr, hd, h⟩ :=
    D.exists_isSplit_naiveModelDatum_standard hB Λ hΛ c hb θ hp ε
  obtain ⟨Φ, -⟩ := Algebra.exists_algEquiv_pi_matrix (K := K) hB
  obtain ⟨-, hdeg⟩ := exists_ne_zero_of_algEquiv_pi_matrix Φ
  have : NeZero (Algebra.deg F B) := ⟨hdeg⟩
  exact ⟨r, d, _, hr, hd, h.isPullback_flagGrassmannianProduct⟩

/-- **Smoothness of the generic fibre.** Under the assumptions of
`exists_isSplit_naiveModelDatum_standard`, the fibre of the naive local model over `Spec L` is
smooth. The naive local model itself need not be smooth or flat over `R`. -/
theorem smooth_pullback_snd_naiveModelDatum_standard
    (hB : ∀ σ : F →ₐ[K] L, let _ := σ.toRingHom.toAlgebra; Algebra.IsSplittingField F B L)
    (Λ : Fin n → D.Lattice) (hΛ : ∀ i, IsBaseChange K (Λ i).toSubmodule.subtype)
    (c : ∀ i, (D.standard R).obj (Λ i) ≃ₗ[R] M) {b : κ → D.order}
    (hb : Submodule.span O (Set.range b) = ⊤) (θ : L ⊗[K] B →ₐ[L] Module.End L V₁)
    {p : MvPolynomial κ R}
    (hp : p.map (algebraMap R L) = LinearMap.projectiveDetPoly fun k ↦ θ (1 ⊗ₜ (b k : B))) :
    Smooth (pullback.snd
      ((D.standard R).naiveModelDatum Λ c b (Module.finrank L V₁) p).scheme.hom
      (Spec.algebraMap R L)) := by
  have := Algebra.IsFiniteSplit.finite_algHom K L F
  obtain ⟨r, d, e, ρ, -, -, h⟩ := D.exists_isSplit_naiveModelDatum_standard hB Λ hΛ c hb θ hp
    (Finite.equivFin (F →ₐ[K] L)).symm
  exact h.smooth_pullback_snd

end TauCeti.ELDatum
