/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Shtuka.Global.Level
import TauCeti.AlgebraicGeometry.Frobenius.Partial.GlobalSections
import TauCeti.AlgebraicGeometry.Shtuka.Global.FrobeniusMatrix
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.RingTheory.Etale.PartialFrobenius.FixedFrame
import TauCeti.RingTheory.Spectrum.Prime.Point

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
`TauCeti.PartialFrobenius.FixedFrameAlgebra`. Its spectrum maps onto `Spec R`, because over
geometric points trivializations exist.

## Main results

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
open FiniteLocallyFreeSheaf (FixedRank)
open Matrix.GeneralLinearGroup (mapEquiv)

namespace GlobalShtuka

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type w} {I' : Type w'} [Fintype I] [Fintype I'] {m : ℕ}
  {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}

section Affine

variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [Algebra R R']
  [IsScalarTower k R R']

/-- Let `X` be affine, let `A` and `h` be invertible matrices over `R ⊗[k] Γ(X, 𝒪_X)` and
`R' ⊗[k] Γ(X, 𝒪_X)`, and let `A'` and `h'` be the corresponding matrices of functions on
`Spec R × X` and `Spec R' × X`. Then `A * φ(h) = h` if and only if `h'⁻¹ * A' = φ(h'⁻¹)` over
`Spec R' × X`. -/
private theorem frobeniusMul_eq_self_iff [Fintype k] [Algebra k Γ(X, ⊤)] [IsAffine X]
    (hf : algebraMap k Γ(X, ⊤) = ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom)
    (A : GL (Fin n) (R ⊗[k] Γ(X, ⊤))) (h : GL (Fin n) (R' ⊗[k] Γ(X, ⊤))) :
    TauCeti.PartialFrobenius.frobeniusMul A.val h.val = h.val ↔
      (mapEquiv _ (tensorGlobalSectionsEquiv hf R') h)⁻¹ *
          (mapEquiv _ (tensorGlobalSectionsEquiv hf R) A).map
            (baseChangeMap f (specOverMap (IsScalarTower.toAlgHom k R R'))).appTop.hom =
        (mapEquiv _ (tensorGlobalSectionsEquiv hf R') h)⁻¹.map
          (partialFrobeniusAppTop f (Over.mk (Spec.algebraMap k R')) ha) := by
  have hinj := Matrix.map_injective (m := Fin n) (n := Fin n)
    (bijective_tensorGlobalSections hf R').injective
  have h₀ (Q : Type u) [CommRing Q] [Algebra k Q] (M : GL (Fin n) (Q ⊗[k] Γ(X, ⊤))) :
      M.val.map (tensorGlobalSections hf Q) =
        (mapEquiv _ (tensorGlobalSectionsEquiv hf Q) M).val := by
    ext i j
    -- `mapEquiv` acts on entries, by definition.
    exact (tensorGlobalSectionsEquiv_apply hf Q (M.val i j)).symm
  have h₁ : (A.val.map (Algebra.TensorProduct.rTensor Γ(X, ⊤)
      (IsScalarTower.toAlgHom k R R'))).map (tensorGlobalSections hf R') =
        ((mapEquiv _ (tensorGlobalSectionsEquiv hf R) A).map
          (baseChangeMap f (specOverMap (IsScalarTower.toAlgHom k R R'))).appTop.hom).val := by
    ext i j
    rw [GeneralLinearGroup.map_apply, ← h₀, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
    exact (baseChangeMap_appTop_tensorGlobalSections hf _ _).symm
  have h₂ : (h.val.map (Algebra.TensorProduct.rTensor Γ(X, ⊤)
      (FiniteField.frobeniusAlgHom k R'))).map (tensorGlobalSections hf R') =
        ((mapEquiv _ (tensorGlobalSectionsEquiv hf R') h).map
          (partialFrobeniusAppTop f (Over.mk (Spec.algebraMap k R')) ha)).val := by
    ext i j
    rw [GeneralLinearGroup.map_apply, ← h₀, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
    exact (partialFrobeniusAppTop_tensorGlobalSections hf R' ha _).symm
  rw [← hinj.eq_iff, TauCeti.PartialFrobenius.frobeniusMul_def, Matrix.map_mul, h₁, h₂, h₀,
    ← Units.val_mul, ← Units.ext_iff, map_inv, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]

variable (ha) in
/-- Let `X` be finite over `k`. Every invertible matrix `A` of functions on `Spec R × X` is of the
form `g⁻¹ * φ(g)` over a finite étale `R`-algebra `R'` whose spectrum maps onto that of `R`. -/
private theorem exists_finite_etale_mul_eq [IsFinite f]
    (A : GL (Fin n) Γ(pullback (Over.mk (Spec.algebraMap k R)).hom f, ⊤)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (ψ : R →ₐ[k] R'),
      ψ.toRingHom.Finite ∧ ψ.toRingHom.Etale ∧
      Function.Surjective (PrimeSpectrum.comap ψ.toRingHom) ∧
      ∃ g : GL (Fin n) Γ(pullback (Over.mk (Spec.algebraMap k R')).hom f, ⊤),
        g * A.map (baseChangeMap f (specOverMap ψ)).appTop.hom =
          g.map (partialFrobeniusAppTop f (Over.mk (Spec.algebraMap k R')) ha) := by
  have : Finite k := Nat.finite_of_card_ne_zero (ha ▸ pow_ne_zero a (Fact.out : p.Prime).ne_zero)
  have := Fintype.ofFinite k
  have : IsAffine X := isAffine_of_isAffineHom f
  -- With this algebra structure, the hypothesis `hf` of `tensorGlobalSectionsEquiv` holds by `rfl`.
  let : Algebra k Γ(X, ⊤) := ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have : Module.Finite k Γ(X, ⊤) := f.moduleFinite_appTop rfl
  let b := Module.finBasis k Γ(X, ⊤)
  obtain ⟨A₀, rfl⟩ := (mapEquiv (Fin n) (tensorGlobalSectionsEquiv rfl R)).surjective A
  let F := TauCeti.PartialFrobenius.FixedFrameAlgebra b A₀.val
  refine ⟨F, inferInstance, inferInstance, IsScalarTower.toAlgHom k R F, ?_, ?_, ?_, ?_⟩
  · exact RingHom.finite_algebraMap.mpr
      (TauCeti.PartialFrobenius.FixedFrameAlgebra.finite b A₀.isUnit)
  · exact RingHom.etale_algebraMap.mpr (TauCeti.PartialFrobenius.FixedFrameAlgebra.etale b A₀.val)
  · intro P
    let K := AlgebraicClosure P.asIdeal.ResidueField
    -- Over the geometric point `K` every shtuka without legs is trivial, by Lang's theorem.
    have hU (j : Fin 0) : legsCompl (PEmpty.elim : PEmpty.{1} → Fin 0)
        (PEmpty.elim : PEmpty.{1} → (Over.mk (Spec.algebraMap k K) ⟶ Over.mk f)) j = ⊤ :=
      legsCompl_eq_top _ isEmptyElim
    obtain ⟨g, hg⟩ := (nonempty_ofMatrix_iso_trivial_iff hU).mp <| nonempty_iso_trivial hU <|
      ofMatrix ha _ _ <| (mapEquiv _ (tensorGlobalSectionsEquiv rfl R) A₀).map
        (baseChangeMap f (specOverMap (IsScalarTower.toAlgHom k R K))).appTop.hom
    obtain ⟨h, hh⟩ := (mapEquiv (Fin n) (tensorGlobalSectionsEquiv rfl K)).surjective g⁻¹
    obtain rfl := inv_eq_iff_eq_inv.mp hh.symm
    let φ : F →ₐ[R] K := TauCeti.PartialFrobenius.FixedFrameAlgebra.lift h.val
      ((frobeniusMul_eq_self_iff rfl A₀ h).mpr hg) h.isUnit
    have := RingHom.ker_isPrime (φ : F →+* K)
    exact ⟨⟨_, this⟩, PrimeSpectrum.ext φ.comap_ker_eq_of_residueField⟩
  · obtain ⟨u, hu⟩ := TauCeti.PartialFrobenius.FixedFrameAlgebra.isUnit_universalFrame b A₀.val
    refine ⟨_, (frobeniusMul_eq_self_iff rfl A₀ u).mp ?_⟩
    rw [hu]
    exact TauCeti.PartialFrobenius.FixedFrameAlgebra.frobeniusMul_universalFrame b A₀.val

end Affine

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
  obtain ⟨γ, hγ⟩ := Spec.map_surjective (hUa.fromSpec ≫ S.hom)
  let : Algebra k Γ(S.left, U) := γ.hom.toAlgebra
  let ψ₁ : Over.mk (Spec.algebraMap k Γ(S.left, U)) ⟶ S := Over.homMk hUa.fromSpec hγ.symm
  have hr : Set.range (baseChangeMap f ψ₁) ⊆ Set.range (pullback.fst S.hom f ⁻¹ᵁ W).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hUW (hUa.range_fromSpec.subset
      ⟨pullback.fst _ f z, congr($(baseChangeMap_fst f ψ₁) z).symm⟩)
  let l := IsOpenImmersion.lift (pullback.fst S.hom f ⁻¹ᵁ W).ι (baseChangeMap f ψ₁) hr
  have hl : l ≫ (pullback.fst S.hom f ⁻¹ᵁ W).ι = baseChangeMap f ψ₁ :=
    IsOpenImmersion.lift_fac _ _ _
  have hx (j : Fin m) : legsCompl c (fun b ↦ ψ₁ ≫ x b) j ≤ baseChangeMap f ψ₁ ⁻¹ᵁ legsCompl c x j :=
    le_top.trans_eq (by rw [hU j, Scheme.Hom.preimage_top])
  have hU₁ (j : Fin m) : legsCompl c (fun b ↦ ψ₁ ≫ x b) j = ⊤ := top_le_iff.mp
    ((preimage_legsCompl_le_comp c ψ₁ x j).trans' (by rw [hU j, Scheme.Hom.preimage_top]))
  let E₁ := (baseChange ψ₁ hx).obj E
  -- The last bundle of `E₁` is the pullback of the last bundle of `E`, by definition.
  let e₁ : E₁.chain.bundle (Fin.last m) ≅ FixedRank.free _ n := ObjectProperty.isoMk _
    ((FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hl).symm.app (E.chain.bundle (Fin.last m)).obj ≪≫
      (FiniteLocallyFreeSheaf.pullback l).mapIso ((FixedRank.toFiniteLocallyFree _ n).mapIso eW) ≪≫
      FiniteLocallyFreeSheaf.pullbackFreeIso l _)
  obtain ⟨A, ⟨eA⟩⟩ := exists_iso_ofMatrix hU₁ E₁ e₁
  -- Trivialize the Frobenius matrix over a finite étale cover.
  obtain ⟨R', _, _, ψ, hfin, het, hsurj, g, hg⟩ := exists_finite_etale_mul_eq ha A
  let π : Spec (.of R') ⟶ Spec (.of Γ(S.left, U)) := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have : IsFinite π := (IsFinite.SpecMap_iff _).mpr hfin
  have : Etale π := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr het
  have : Surjective π := ⟨hsurj⟩
  refine ⟨U, hsU, Over.mk (Spec.algebraMap k R'), specOverMap ψ ≫ ψ₁, π ≫ hUa.isoSpec.inv, ?_,
    inferInstance, inferInstance, inferInstance, fun c' x' ↦ ?_⟩
  · have hψ₁ : ψ₁.left = hUa.fromSpec := Over.homMk_left _ _
    rw [Category.assoc, IsAffineOpen.isoSpec_inv_ι, Over.comp_left, specOverMap_left, hψ₁]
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
