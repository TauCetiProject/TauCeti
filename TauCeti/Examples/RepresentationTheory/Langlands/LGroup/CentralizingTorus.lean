/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.RelativeTorus
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic

/-!
# Maximal tori centralizing a parameter with values in an L-group

Let `r` be a homomorphism from a group to an L-group `G(k) ⋊ W` over an algebraically closed field
`k`. A torus `T` of `G` maximal among those centralizing the image of `r` determines the subgroup
`M` of the L-group that centralizes `T`, and `r` takes values in `M`. The example shows that the
`G(k)`-conjugacy class of the pair of `r` and `M` depends only on the `G(k)`-conjugacy class of `r`.
-/

open CategoryTheory SemidirectProduct TauCeti TauCeti.CommHopfAlgCat TauCeti.HopfIdeal
  TauCeti.Langlands

universe u

/-- Let `r'` be the conjugate of `r` by the point `a` of `G`, and let `T` and `T'` be maximal tori
centralizing `r` and `r'`. Some point of `G` conjugates `r` to `r'` and the centralizer of `T` in
the L-group to that of `T'`. -/
example {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {W Γ : Type*} [Group W] [Group Γ] {σ : W →* Aut H.obj} {I J : HopfIdeal k H}
    (r r' : Γ →* LGroup σ k) (a : WithConv (H →ₐ[k] k))
    (hr : ∀ γ, MulAut.conj (inl a) (r γ) = r' γ)
    (hI : IsMaximalTorusIn H ((inl : _ →* LGroup σ k) ⁻¹' (Set.range r).centralizer) I)
    (hJ : IsMaximalTorusIn H ((inl : _ →* LGroup σ k) ⁻¹' (Set.range r').centralizer) J) :
    ∃ g : WithConv (H →ₐ[k] k), (∀ γ, MulAut.conj (inl g) (r γ) = r' γ) ∧
      (Subgroup.centralizer ((inl : _ →* LGroup σ k) ''
        quotientPointsSubgroup H.obj I (CommAlgCat.of k k))).map
          (MulAut.conj (inl g : LGroup σ k)).toMonoidHom =
      Subgroup.centralizer ((inl : _ →* LGroup σ k) ''
        quotientPointsSubgroup H.obj J (CommAlgCat.of k k)) := by
  have hrange : Set.range r' = MulAut.conj (inl a : LGroup σ k) '' Set.range r := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun γ ↦ (hr γ).symm)
  rw [hrange] at hJ
  obtain ⟨g, hg, rfl⟩ := hI.exists_conj_eq_and_conjugate_eq (ι := inl) a hJ
  exact ⟨g, fun γ ↦ (hg _ ⟨γ, rfl⟩).trans (hr γ), (centralizer_image_conjugate inl I g).symm⟩
