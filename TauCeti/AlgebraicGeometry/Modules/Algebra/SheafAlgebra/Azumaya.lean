/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Quaternion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Modules.Algebra.SheafAlgebra.Matrix
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.Algebra.Azumaya.EtaleLocal
import TauCeti.Algebra.Azumaya.Fibre

/-!
# Azumaya sheaves of algebras on a scheme

A quasi-coherent sheaf of algebras `A` on a scheme `X` is *Azumaya* if there is an étale covering
`{Uᵢ ⟶ X}` such that each `A|_{Uᵢ}` is isomorphic, as a sheaf of algebras, to a matrix algebra
`Mat_{dᵢ}(𝒪_{Uᵢ})` with `dᵢ` positive. The sizes `dᵢ` may vary with `i`.

Azumaya sheaves of algebras are stable under pullback, tensor product and opposite. On `Spec R` they
are the sheaves of algebras associated with the Azumaya algebras over `R`, in the sense of Mathlib's
`IsAzumaya`.

## Main declarations

* `TauCeti.AlgebraicGeometry.SheafAlgebra.IsAzumaya`: the definition, with the pointwise form
  `TauCeti.AlgebraicGeometry.SheafAlgebra.isAzumaya_iff_forall_exists_etale`.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.IsAzumaya.tensorUnit`: the scalar algebra is Azumaya.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.IsAzumaya.pullback`,
  `TauCeti.AlgebraicGeometry.SheafAlgebra.IsAzumaya.tensorObj`,
  `TauCeti.AlgebraicGeometry.SheafAlgebra.IsAzumaya.opposite`: stability properties.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.isAzumaya_ofAlgebra_iff`: the sheaf of algebras on
  `Spec R` of an `R`-algebra `A` is Azumaya if and only if `A` is Azumaya over `R`. In particular
  the dual numbers over a field and the Lipschitz order over `ℤ` do not give Azumaya sheaves.

## References

* The Stacks Project, Section 59.62 (Tag 0A2J).
* A. Grothendieck, *Le groupe de Brauer I : algèbres d'Azumaya et interprétations diverses*,
  Séminaire Bourbaki 290, 1964/65, Théorème 5.1, p. 210.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Quaternion TensorProduct

namespace TauCeti.AlgebraicGeometry.SheafAlgebra

open _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {A B : SheafAlgebra X}

/-- A quasi-coherent sheaf of algebras on `X` is *Azumaya* if it is étale-locally on `X` a matrix
algebra of positive size. -/
def IsAzumaya (A : SheafAlgebra X) : Prop :=
  ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) X, ∀ i, ∃ d : ℕ, 0 < d ∧
    Nonempty ((pullback (𝒰.f i)).obj A ≅ matrix (𝒰.X i) (Fin d))

lemma isAzumaya_def : A.IsAzumaya ↔
    ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) X, ∀ i, ∃ d : ℕ, 0 < d ∧
      Nonempty ((pullback (𝒰.f i)).obj A ≅ matrix (𝒰.X i) (Fin d)) :=
  .rfl

/-- A sheaf of algebras is Azumaya if and only if each point has an étale neighbourhood on which it
is a matrix algebra of positive size. -/
theorem isAzumaya_iff_forall_exists_etale : A.IsAzumaya ↔
    ∀ x : X, ∃ (U : Scheme.{u}) (f : U ⟶ X), Etale f ∧ x ∈ Set.range f ∧ ∃ d : ℕ, 0 < d ∧
      Nonempty ((pullback f).obj A ≅ matrix U (Fin d)) := by
  refine ⟨fun ⟨𝒰, h𝒰⟩ x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hcover, hétale⟩ := (Scheme.presieve₀_mem_precoverage_iff _).mp 𝒰.mem₀
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨_, 𝒰.f i, hétale i, hi, h𝒰 i⟩
  · choose U f hf hx h using h
    exact ⟨.mkOfCovers X U f (fun x ↦ ⟨x, hx x⟩) hf, h⟩

/-- A sheaf of algebras isomorphic to a matrix algebra over `U ⟶ X` is isomorphic to a matrix
algebra of the same size over every `V ⟶ X` factoring through `U`. -/
theorem nonempty_pullback_comp_iso_matrix {U V : Scheme.{u}} {f : U ⟶ X} {n : Type} [Fintype n]
    [DecidableEq n] (h : Nonempty ((pullback f).obj A ≅ matrix U n)) (g : V ⟶ U) :
    Nonempty ((pullback (g ≫ f)).obj A ≅ matrix V n) :=
  h.map fun e ↦ ((pullbackComp g f).app A).symm ≪≫ (pullback g).mapIso e ≪≫ pullbackMatrixIso n g

namespace IsAzumaya

/-- Being Azumaya is invariant under isomorphism. -/
theorem of_iso (hA : A.IsAzumaya) (e : A ≅ B) : B.IsAzumaya := by
  obtain ⟨𝒰, h⟩ := hA
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨d, hd, ⟨e'⟩⟩ := h i
  exact ⟨d, hd, ⟨(SheafAlgebra.pullback _).mapIso e.symm ≪≫ e'⟩⟩

/-- **Azumaya sheaves of algebras are stable under pullback** along every morphism of schemes. -/
theorem pullback (hA : A.IsAzumaya) (g : Y ⟶ X) : ((SheafAlgebra.pullback g).obj A).IsAzumaya := by
  rw [isAzumaya_iff_forall_exists_etale] at hA ⊢
  intro y
  obtain ⟨U, f, hf, ⟨u, hu⟩, d, hd, h⟩ := hA (g y)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback y u hu.symm
  refine ⟨_, Limits.pullback.fst g f, inferInstance, ⟨z, hz⟩, d, hd, ?_⟩
  -- The restriction factors through `U`, where `A` is a matrix algebra.
  have h' := nonempty_pullback_comp_iso_matrix h (Limits.pullback.snd g f)
  rw [← Limits.pullback.condition] at h'
  exact h'.map ((pullbackComp _ g).app A ≪≫ ·)

/-- A matrix algebra of positive size is Azumaya. -/
theorem matrix (X : Scheme.{u}) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] :
    (SheafAlgebra.matrix X n).IsAzumaya :=
  isAzumaya_iff_forall_exists_etale.mpr fun x ↦
    ⟨X, 𝟙 X, inferInstance, ⟨x, rfl⟩, Fintype.card n, Fintype.card_pos,
      ⟨pullbackMatrixIso n (𝟙 X) ≪≫ matrixReindexIso X (Fintype.equivFin n)⟩⟩

/-- The scalar algebra `𝒪_X` is Azumaya. -/
theorem tensorUnit (X : Scheme.{u}) : (𝟙_ (SheafAlgebra X)).IsAzumaya :=
  (matrix X Unit).of_iso (matrixUniqueIso X Unit)

/-- **The tensor product of two Azumaya sheaves of algebras is Azumaya.** -/
theorem tensorObj (hA : A.IsAzumaya) (hB : B.IsAzumaya) : (A ⊗ B).IsAzumaya := by
  rw [isAzumaya_iff_forall_exists_etale] at hA hB ⊢
  intro x
  obtain ⟨U, f, hf, ⟨u, hu⟩, d, hd, h⟩ := hA x
  obtain ⟨V, g, hg, ⟨v, hv⟩, e, he, h'⟩ := hB x
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback u v (hu.trans hv.symm)
  -- Both algebras are matrix algebras over the fibre product of the two neighbourhoods.
  obtain ⟨i⟩ := nonempty_pullback_comp_iso_matrix h (Limits.pullback.fst f g)
  have h'' := nonempty_pullback_comp_iso_matrix h' (Limits.pullback.snd f g)
  rw [← Limits.pullback.condition] at h''
  obtain ⟨j⟩ := h''
  exact ⟨_, Limits.pullback.fst f g ≫ f, inferInstance, ⟨z, by simp [hz, hu]⟩, d * e,
    Nat.mul_pos hd he, ⟨pullbackTensorIso _ A B ≪≫ (i ⊗ᵢ j) ≪≫ matrixTensorIso _ _ _ ≪≫
      matrixReindexIso _ finProdFinEquiv⟩⟩

/-- **The opposite of an Azumaya sheaf of algebras is Azumaya.** -/
theorem opposite (hA : A.IsAzumaya) : A.opposite.IsAzumaya := by
  obtain ⟨𝒰, h⟩ := hA
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨d, hd, ⟨e⟩⟩ := h i
  exact ⟨d, hd, ⟨pullbackOppositeIso _ A ≪≫ oppositeIso e ≪≫ matrixOppositeIso _ _⟩⟩

end IsAzumaya

/-- Being Azumaya is invariant under isomorphism. -/
theorem isAzumaya_congr (e : A ≅ B) : A.IsAzumaya ↔ B.IsAzumaya :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

section Affine

variable {R : Type u} [CommRing R] {C : Type u} [Ring C] [Algebra R C]

/-- The restriction of the sheaf of algebras of `C` along `Spec S ⟶ Spec R` is a matrix algebra if
and only if `S ⊗[R] C` is an algebra of matrices over `S`. -/
theorem nonempty_pullback_ofAlgebra_iso_matrix_iff (S : Type u) [CommRing S] [Algebra R S]
    (n : Type) [Fintype n] [DecidableEq n] :
    Nonempty ((pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (ofAlgebra R C) ≅
      matrix (Spec (.of S)) n) ↔ Nonempty (S ⊗[R] C ≃ₐ[S] Matrix n n S) :=
  Iff.trans
    ⟨Nonempty.map fun e ↦ (pullbackOfAlgebraIso R S C).symm ≪≫ e ≪≫ matrixSpecIso n S,
      Nonempty.map fun e ↦ pullbackOfAlgebraIso R S C ≪≫ e ≪≫ (matrixSpecIso n S).symm⟩
    nonempty_ofAlgebra_iso_iff

/-- **On an affine scheme, Azumaya sheaves of algebras are Azumaya algebras.** The sheaf of algebras
on `Spec R` associated with an `R`-algebra `C` is étale-locally a matrix algebra of positive size if
and only if `C` is an Azumaya algebra over `R`. -/
theorem isAzumaya_ofAlgebra_iff : (ofAlgebra R C).IsAzumaya ↔ _root_.IsAzumaya R C := by
  rw [isAzumaya_iff_forall_exists_etale, IsAzumaya.iff_forall_exists_etale_algEquiv_matrix]
  refine forall_congr' fun p ↦ ⟨fun ⟨U, f, hf, ⟨u, hu⟩, d, hd, h⟩ ↦ ?_,
    fun ⟨d, hd, S, _, _, hS, hp, h⟩ ↦ ?_⟩
  · -- Shrink the étale neighbourhood `U` to an affine one, `Spec S`.
    let i := U.affineOpenCover.idx u
    obtain ⟨y, hy⟩ := U.affineOpenCover.covers u
    let S : CommRingCat.{u} := U.affineOpenCover.X i
    let g : Spec S ⟶ U := U.affineOpenCover.f i
    have : IsOpenImmersion g := U.affineOpenCover.map_prop i
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ f)
    let : Algebra R S := φ.hom.toAlgebra
    have h' := nonempty_pullback_comp_iso_matrix h g
    rw [← hφ] at h'
    have hét : Etale (Spec.map φ) := hφ ▸ inferInstance
    refine ⟨d, hd, S, inferInstance, inferInstance,
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hét).toAlgebra, ⟨y, ?_⟩,
      (nonempty_pullback_ofAlgebra_iso_matrix_iff S (Fin d)).mp h'⟩
    -- `algebraMap R S` is `φ.hom`, and `Spec.map φ` is `PrimeSpectrum.comap φ.hom` on points.
    exact (Spec.map_apply φ y).symm.trans <| congr($hφ y).trans <|
      (Scheme.Hom.comp_apply g f y).trans <| (congrArg f hy).trans hu
  · refine ⟨_, Spec.map (CommRingCat.ofHom (algebraMap R S)),
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ?_, hp, d, hd,
      (nonempty_pullback_ofAlgebra_iso_matrix_iff S (Fin d)).mpr h⟩
    exact RingHom.etale_algebraMap.mpr hS

/-- The dual numbers over a field `k` do not give an Azumaya sheaf of algebras on `Spec k`. -/
theorem not_isAzumaya_ofAlgebra_dualNumber (k : Type u) [Field k] :
    ¬ (ofAlgebra k (DualNumber k)).IsAzumaya :=
  isAzumaya_ofAlgebra_iff.not.mpr (not_isAzumaya_dualNumber k)

/-- The Lipschitz order of integer quaternions does not give an Azumaya sheaf of algebras on
`Spec ℤ`. -/
theorem not_isAzumaya_ofAlgebra_quaternion_int : ¬ (ofAlgebra ℤ ℍ[ℤ]).IsAzumaya :=
  isAzumaya_ofAlgebra_iff.not.mpr not_isAzumaya_quaternion_int

end Affine

end TauCeti.AlgebraicGeometry.SheafAlgebra
