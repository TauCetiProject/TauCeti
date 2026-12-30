/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Shtuka.Global.Level
public import TauCeti.RingTheory.Etale.PartialFrobenius.FixedFrame
import TauCeti.Algebra.Category.Ring.IsoToRingEquiv
import TauCeti.AlgebraicGeometry.Frobenius.Partial.GlobalSections
import TauCeti.AlgebraicGeometry.Shtuka.Global.FrobeniusMatrix
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Étale-local existence of level structures

Let `N` be a finite scheme over a finite field `k`. Over a separably closed field every shtuka on
`N` without legs is trivial, by Lang's theorem. We prove the statement for families: a shtuka on `N`
without legs over an arbitrary `k`-scheme `S` becomes trivial over a finite étale cover of a
neighbourhood of any given point of `S`. Applied to the restriction of a shtuka to `S × N`, this
shows that a global shtuka whose legs avoid the level `N` has full level structures along `N` étale
locally on `S`.

Over a connected affine base, `GL_n(Γ(N, 𝒪_N))` acts simply transitively on the level structures
(`TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.existsUnique_smul_eq`). The present file
supplies the local existence needed to see that forgetting the level structure is a torsor under
this finite group over a general base.

For the proof, shrink `S` to an affine open `Spec R` over which the bundle on `S × N` is free. Then
the shtuka is given by its Frobenius matrix `A`, an invertible matrix over
`Γ(Spec R × N, 𝒪) = R ⊗[k] Γ(N, 𝒪_N)`, and a trivialization over an `R`-algebra `R'` is an
invertible matrix `h` over `R' ⊗[k] Γ(N, 𝒪_N)` with `A * φ(h) = h`, for `φ` the partial Frobenius.
These matrices are represented by the finite étale `R`-algebra
`TauCeti.PartialFrobenius.FixedFrameAlgebra`. It is faithfully flat, because over geometric points
trivializations exist, so that its spectrum maps onto `Spec R`.

## Main results

* `TauCeti.PartialFrobenius.exists_isUnit_frobeniusMul_eq_self`: Lang's theorem for the partial
  Frobenius of `K ⊗[k] B`, for `K` separably closed;
* `TauCeti.PartialFrobenius.FixedFrameAlgebra.faithfullyFlat`: the algebra of fixed frames of an
  invertible matrix is faithfully flat;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.exists_mem_finite_etale_iso_trivial`: shtukas without
  legs on a finite `k`-scheme are étale locally trivial;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.exists_mem_finite_etale`: level structures
  exist étale locally.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1.
* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, Modular functions of one
  variable III, Lecture Notes in Math. 350 (1973), §4.1.
-/

public section

open CategoryTheory Limits Matrix
open scoped TensorProduct

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open Matrix.GeneralLinearGroup (mapEquiv)
open TauCeti.PartialFrobenius (frobeniusMul)

namespace GlobalShtuka

/-- Let `X` be finite over `k` and `K` separably closed. Over `K`, every shtuka on `X` without legs
is trivial, by Lang's theorem. So for every invertible matrix `A` over `R ⊗[k] Γ(X, 𝒪_X)` there is
an invertible `h` over `K ⊗[k] Γ(X, 𝒪_X)` with `A * φ(h) = h`. -/
private theorem exists_frobeniusMul_eq_self_of_isFinite {k R : Type u} [Field k] [Fintype k]
    [CommRing R] [Algebra k R] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsFinite f] {n : ℕ}
    (K : Type u) [Field K] [IsSepClosed K] [Algebra k K] [Algebra R K] [IsScalarTower k R K] :
    letI : Algebra k Γ(X, ⊤) := ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
    ∀ A : GL (Fin n) (R ⊗[k] Γ(X, ⊤)),
      ∃ h : GL (Fin n) (K ⊗[k] Γ(X, ⊤)), frobeniusMul A.val h.val = h.val := by
  let : Algebra k Γ(X, ⊤) := ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have hf : algebraMap k Γ(X, ⊤) = ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom :=
    RingHom.algebraMap_toAlgebra _
  intro A
  have : IsAffine X := isAffine_of_isAffineHom f
  obtain ⟨p, _⟩ := CharP.exists k
  obtain ⟨a, hp, ha⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hp⟩
  rw [← Nat.card_eq_fintype_card] at ha
  have hU (j : Fin 0) : legsCompl (PEmpty.elim : PEmpty.{1} → Fin 0)
      (PEmpty.elim : PEmpty.{1} → (Over.mk (Spec.algebraMap k K) ⟶ Over.mk f)) j = ⊤ :=
    legsCompl_eq_top _ isEmptyElim
  obtain ⟨g, hg⟩ := (nonempty_ofMatrix_iso_trivial_iff fun j ↦
    have := FiniteLocallyFreeSheaf.isEquivalence_pullback_ι_of_eq_top (hU j)
    inferInstance).mp <| nonempty_iso_trivial hU <|
    ofMatrix ha _ _ <| (mapEquiv _ (tensorGlobalSectionsEquiv hf R) A).map
      (baseChangeMap f (specOverMap (IsScalarTower.toAlgHom k R K))).appTop.hom
  obtain ⟨h, hh⟩ := (mapEquiv (Fin n) (tensorGlobalSectionsEquiv hf K)).surjective g⁻¹
  obtain rfl := inv_eq_iff_eq_inv.mp hh.symm
  exact ⟨h, (frobeniusMul_eq_self_iff_inv_mul_eq hf A h).mpr hg⟩

end GlobalShtuka

end TauCeti.AlgebraicGeometry

namespace TauCeti.PartialFrobenius

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme TauCeti.AlgebraicGeometry
open Algebra.TensorProduct (lTensor)

variable {k R B : Type u} [Field k] [Fintype k] [CommRing R] [Algebra k R] [CommRing B]
  [Algebra k B] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι (R ⊗[k] B)}

/-- **Lang's theorem for a partial Frobenius.** Let `B` be a finite algebra over the finite field
`k`, let `R` be a `k`-algebra and let `K` be a separably closed field over `R`. For every invertible
matrix `A` over `R ⊗[k] B` there is an invertible matrix `h` over `K ⊗[k] B` with `A * φ(h) = h`,
where `φ` is the partial Frobenius `c ⊗ x ↦ c ^ q ⊗ x`. -/
theorem exists_isUnit_frobeniusMul_eq_self [Module.Finite k B] (hA : IsUnit A) (K : Type u)
    [Field K] [IsSepClosed K] [Algebra k K] [Algebra R K] [IsScalarTower k R K] :
    ∃ h : Matrix ι ι (K ⊗[k] B), IsUnit h ∧ frobeniusMul A h = h := by
  let f : Spec (.of B) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k B))
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  -- With this algebra structure, `B` is `Γ(Spec B, 𝒪)` as a `k`-algebra.
  let : Algebra k Γ(Spec (.of B), ⊤) := ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  let e : B ≃ₐ[k] Γ(Spec (.of B), ⊤) :=
    AlgEquiv.ofCommutes (ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv fun c ↦ by
      rw [RingHom.algebraMap_toAlgebra, ← ΓSpecIso_inv_naturality,
        Iso.commRingCatIsoToRingEquiv_apply, Iso.symm_hom, CommRingCat.hom_comp, RingHom.comp_apply,
        CommRingCat.hom_ofHom]
  let σ := Fintype.equivFin ι
  let A₁ := A.submatrix σ.symm σ.symm
  have hσ : A₁.submatrix σ σ = A := by simp [A₁]
  obtain ⟨A₂, hA₂⟩ := ((isUnit_submatrix_equiv σ.symm σ.symm).mpr hA).map
    (lTensor (S := k) R e.toAlgHom).mapMatrix
  obtain ⟨h, hh⟩ := GlobalShtuka.exists_frobeniusMul_eq_self_of_isFinite f K A₂
  have hA₁ : A₂.val.map (lTensor (S := k) R e.symm.toAlgHom) = A₁ := by
    rw [hA₂, AlgHom.mapMatrix_apply, Matrix.map_map, ← AlgHom.coe_comp,
      ← Algebra.TensorProduct.map_comp]
    simp [A₁]
  have h₁ := frobeniusMul_map_lTensor A₂.val e.symm.toAlgHom h.val
  rw [hh, hA₁] at h₁
  refine ⟨(h.val.map (lTensor (S := k) K e.symm.toAlgHom)).submatrix σ σ, ?_, ?_⟩
  · rw [isUnit_submatrix_equiv, ← AlgHom.mapMatrix_apply]
    exact h.isUnit.map _
  · conv_rhs => rw [← h₁]
    rw [TauCeti.PartialFrobenius.frobeniusMul_def, TauCeti.PartialFrobenius.frobeniusMul_def,
      ← submatrix_mul_equiv _ _ σ σ σ]
    simp only [submatrix_map, hσ]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ k B)

/-- If `A` is invertible, the algebra of fixed frames has a point with values in every separably
closed field `K` over `R`. -/
theorem FixedFrameAlgebra.nonempty_algHom_of_isSepClosed (hA : IsUnit A) (K : Type u) [Field K]
    [IsSepClosed K] [Algebra R K] : Nonempty (FixedFrameAlgebra b A →ₐ[R] K) := by
  let : Algebra k K := Algebra.compHom K (algebraMap k R)
  have : IsScalarTower k R K := .of_algebraMap_eq' rfl
  have := Module.Finite.of_basis b
  obtain ⟨h, hu, hh⟩ := exists_isUnit_frobeniusMul_eq_self hA K
  exact ⟨FixedFrameAlgebra.lift h hh hu⟩

/-- If `A` is invertible, the algebra of fixed frames is faithfully flat over `R`. -/
theorem FixedFrameAlgebra.faithfullyFlat (hA : IsUnit A) :
    Module.FaithfullyFlat R (FixedFrameAlgebra b A) := by
  refine .of_comap_surjective fun P ↦ ?_
  let K := AlgebraicClosure P.asIdeal.ResidueField
  obtain ⟨φ⟩ := FixedFrameAlgebra.nonempty_algHom_of_isSepClosed b hA K
  have := RingHom.ker_isPrime (φ : FixedFrameAlgebra b A →+* K)
  exact ⟨⟨_, this⟩, PrimeSpectrum.ext φ.comap_ker_eq_of_residueField⟩

end TauCeti.PartialFrobenius

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank)
open Matrix.GeneralLinearGroup (mapEquiv)
open TauCeti.PartialFrobenius (FixedFrameAlgebra)

namespace GlobalShtuka

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type w} {I' : Type w'} [Fintype I] [Fintype I'] {m : ℕ}
  {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}

variable (ha) in
/-- Let `X` be finite over `k`. Every invertible matrix `A` of functions on `Spec R × X` is of the
form `g⁻¹ * φ(g)` over a finite étale `R`-algebra `R'` whose spectrum maps onto that of `R`. -/
private theorem exists_finite_etale_mul_eq {R : Type u} [CommRing R] [Algebra k R] [IsFinite f]
    (A : GL (Fin n) Γ(pullback (Over.mk (Spec.algebraMap k R)).hom f, ⊤)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (ψ : R →ₐ[k] R'),
      ψ.toRingHom.Finite ∧ ψ.toRingHom.Etale ∧
      Function.Surjective (PrimeSpectrum.comap ψ.toRingHom) ∧
      ∃ g : GL (Fin n) Γ(pullback (Over.mk (Spec.algebraMap k R')).hom f, ⊤),
        g * A.map (baseChangeMap f (specOverMap ψ)).appTop.hom =
          g.map (partialFrobeniusAppTop f (Over.mk (Spec.algebraMap k R')) ha) := by
  have : Finite k := finite_of_natCard_eq_pow (Fact.out : p.Prime).ne_zero ha
  have := Fintype.ofFinite k
  have : IsAffine X := isAffine_of_isAffineHom f
  -- With this algebra structure, the hypothesis `hf` of `tensorGlobalSectionsEquiv` holds by `rfl`.
  let : Algebra k Γ(X, ⊤) := ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have : Module.Finite k Γ(X, ⊤) := f.moduleFinite_appTop rfl
  let b := Module.finBasis k Γ(X, ⊤)
  obtain ⟨A₀, rfl⟩ := (mapEquiv (Fin n) (tensorGlobalSectionsEquiv rfl R)).surjective A
  let F := FixedFrameAlgebra b A₀.val
  have hψ : (IsScalarTower.toAlgHom k R F).toRingHom = algebraMap R F :=
    IsScalarTower.coe_toAlgHom k R F
  refine ⟨F, inferInstance, inferInstance, IsScalarTower.toAlgHom k R F, ?_, ?_, ?_, ?_⟩
  · rw [hψ]
    exact RingHom.finite_algebraMap.mpr (FixedFrameAlgebra.finite b A₀.isUnit)
  · rw [hψ]
    exact RingHom.etale_algebraMap.mpr inferInstance
  · rw [hψ]
    have := FixedFrameAlgebra.faithfullyFlat b A₀.isUnit
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := F)
  · obtain ⟨u, hu⟩ := FixedFrameAlgebra.isUnit_universalFrame b A₀.val
    refine ⟨_, (frobeniusMul_eq_self_iff_inv_mul_eq rfl A₀ u).mp ?_⟩
    rw [hu]
    exact FixedFrameAlgebra.frobeniusMul_universalFrame b A₀.val

/-- **Shtukas without legs on a finite scheme are étale locally trivial.** Let `X` be finite over
the finite field `k`, and let `E` be a global shtuka on `X` over a `k`-scheme `S` whose
modifications are defined everywhere, for instance a shtuka without legs. Every point of `S` has an
open neighbourhood `U` with a finite étale surjective morphism `T ⟶ U` such that the base change of
`E` to `T` is trivial. The legs of the base change play no role, since its modifications are defined
everywhere. -/
theorem exists_mem_finite_etale_iso_trivial [IsFinite f] (hU : ∀ j, legsCompl c x j = ⊤)
    (E : GlobalShtuka ha c n x) (s : S.left) :
    ∃ (U : S.left.Opens) (_ : s ∈ U) (T : Over (Spec (.of k))) (ψ : T ⟶ S) (g : T.left ⟶ U),
      g ≫ U.ι = ψ.left ∧ IsFinite g ∧ Etale g ∧ Surjective g ∧
      ∀ (c' : I' → Fin m) (x' : I' → (T ⟶ Over.mk f)),
        Nonempty ((baseChange ψ fun j ↦ le_top.trans_eq (by
          rw [hU j, Scheme.Hom.preimage_top])).obj E ≅ trivial ha c' n x') := by
  -- Shrink `S` to an affine open over which the last bundle is free.
  obtain ⟨W, hsW, ⟨eW⟩⟩ := FixedRank.exists_mem_nonempty_pullback_iso_free (pullback.fst S.hom f)
    (E.chain.bundle (Fin.last m)) s
  obtain ⟨U, hUa, hsU, hUW⟩ := exists_isAffineOpen_mem_and_subset hsW
  let : Algebra k Γ(S.left, U) := S.sectionsAlgebra U
  let ψ₁ : Over.mk (Spec.algebraMap k Γ(S.left, U)) ⟶ S :=
    Over.homMk hUa.fromSpec (S.hom.fromSpec_toSpec hUa)
  have hψ₁ : ψ₁.left = hUa.fromSpec := Over.homMk_left _ _
  have hr : Set.range (baseChangeMap f ψ₁) ⊆ Set.range (pullback.fst S.hom f ⁻¹ᵁ W).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
      baseChangeMap_fst, Scheme.Hom.comp_apply, hψ₁]
    exact hUW (hUa.range_fromSpec.subset (Set.mem_range_self _))
  let l := IsOpenImmersion.lift (pullback.fst S.hom f ⁻¹ᵁ W).ι (baseChangeMap f ψ₁) hr
  have hl : l ≫ (pullback.fst S.hom f ⁻¹ᵁ W).ι = baseChangeMap f ψ₁ :=
    IsOpenImmersion.lift_fac _ _ _
  have hx (j : Fin m) : legsCompl c (fun b ↦ ψ₁ ≫ x b) j ≤ baseChangeMap f ψ₁ ⁻¹ᵁ legsCompl c x j :=
    le_top.trans_eq (by rw [hU j, Scheme.Hom.preimage_top])
  have hU₁ (j : Fin m) : legsCompl c (fun b ↦ ψ₁ ≫ x b) j = ⊤ := top_le_iff.mp
    ((preimage_legsCompl_le_comp c ψ₁ x j).trans' (by rw [hU j, Scheme.Hom.preimage_top]))
  let E₁ := (baseChange ψ₁ hx).obj E
  have h₁ := FixedRank.nonempty_pullback_comp_iso_free l (pullback.fst S.hom f ⁻¹ᵁ W).ι
    (E.chain.bundle (Fin.last m)) ⟨eW⟩
  rw [hl] at h₁
  -- The last bundle of `E₁` is the pullback of the last bundle of `E`, by definition.
  obtain ⟨e₁⟩ : Nonempty (E₁.chain.bundle (Fin.last m) ≅ FixedRank.free _ n) := h₁
  obtain ⟨A, ⟨eA⟩⟩ := exists_iso_ofMatrix hU₁ E₁ e₁
  -- Trivialize the Frobenius matrix over a finite étale cover.
  obtain ⟨R', _, _, ψ, hfin, het, hsurj, g, hg⟩ := exists_finite_etale_mul_eq ha A
  let π : Spec (.of R') ⟶ Spec (.of Γ(S.left, U)) := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have : IsFinite π := (IsFinite.SpecMap_iff _).mpr hfin
  have : Etale π := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr het
  have : Surjective π := ⟨fun y ↦ (hsurj y).imp fun z hz ↦ (Spec.map_apply _ z).trans hz⟩
  refine ⟨U, hsU, Over.mk (Spec.algebraMap k R'), specOverMap ψ ≫ ψ₁, π ≫ hUa.isoSpec.inv, ?_,
    inferInstance, inferInstance, inferInstance, fun c' x' ↦ ?_⟩
  · rw [Category.assoc, IsAffineOpen.isoSpec_inv_ι, Over.comp_left, specOverMap_left, hψ₁]
  · have hx' (j : Fin m) : legsCompl c' x' j ≤
        baseChangeMap f (specOverMap ψ) ⁻¹ᵁ legsCompl c (fun b ↦ ψ₁ ≫ x b) j :=
      le_top.trans_eq (by rw [hU₁ j, Scheme.Hom.preimage_top])
    -- `baseChange φ` is `GlobalShtuka.pullback (baseChangeMap f φ)` by definition, so that
    -- `pullbackOfMatrixIso` applies to it. The matrix of the pullback is written with
    -- `baseChangeMap f (specOverMap ψ)` as in `hg`.
    exact ⟨((baseChangeComp (specOverMap ψ) ψ₁ hx hx').symm.app E) ≪≫
      (baseChange (specOverMap ψ) hx').mapIso eA ≪≫ pullbackOfMatrixIso _ _ _ A ≪≫
      ofMatrixIso g (hg.trans (one_mul _).symm) ≪≫ ofMatrixOneIso ha c' n x'⟩

/-- **Level structures exist étale locally.** Let `N` be finite over `k` and let `E` be a global
shtuka over a `k`-scheme `S` whose legs avoid `i : N ⟶ X`. Every point of `S` has an open
neighbourhood `U` with a finite étale surjective morphism `T ⟶ U` such that the base change of `E`
to `T` has a full level structure along `N`. The base change is taken with any legs `x'` over `T`
for which it is defined and which avoid `N`. If `X` is separated these can be the base changes of
the legs of `E`, by `legsCompl_comp` and `LegsAvoid.baseChange`. -/
theorem LevelStructure.exists_mem_finite_etale {N : Over (Spec (.of k))}
    [IsFinite N.hom] {i : N ⟶ Over.mk f} (h : LegsAvoid c x i) (E : GlobalShtuka ha c n x)
    (s : S.left) :
    ∃ (U : S.left.Opens) (_ : s ∈ U) (T : Over (Spec (.of k))) (ψ : T ⟶ S) (g : T.left ⟶ U),
      g ≫ U.ι = ψ.left ∧ IsFinite g ∧ Etale g ∧ Surjective g ∧
      ∀ (c' : I' → Fin m) (x' : I' → (T ⟶ Over.mk f))
        (hx : ∀ j, legsCompl c' x' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c x j)
        (h' : LegsAvoid c' x' i),
        Nonempty (LevelStructure h' ((GlobalShtuka.baseChange ψ hx).obj E)) := by
  obtain ⟨U, hs, T, ψ, g, hg, h₁, h₂, h₃, H⟩ := exists_mem_finite_etale_iso_trivial
    (I' := PEmpty.{1}) (fun _ ↦ legsCompl_eq_top _ isEmptyElim) ((restrictLevel i h).obj E) s
  obtain ⟨e⟩ := H PEmpty.elim PEmpty.elim
  exact ⟨U, hs, T, ψ, g, hg, h₁, h₂, h₃, fun _ _ hx h' ↦
    ⟨(baseChangeRestrictLevel h ψ hx h').app E ≪≫ e⟩⟩

end GlobalShtuka

end TauCeti.AlgebraicGeometry
